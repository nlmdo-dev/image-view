"""
Image Viewer + Benchmark (v6 - TỐI ƯU HIỆU NĂNG): xem ảnh, chấm Đúng/Sai, đánh dấu lỗi nghiêm trọng, thống kê.
Chức năng, phím tắt, định dạng dữ liệu GIỮ NGUYÊN như v5 (đọc/ghi cùng image_review.json, cùng file ghim).

Cài đặt:  pip install pillow
Chạy:     python image_viewer_v6.py

Các tối ưu chính so với v5:
  * Quét folder chạy NỀN (không treo giao diện); danh sách dựng bằng 1 lần insert, chỉ tô màu dòng đã chấm.
  * Bộ lọc đọc biến Tk 1 lần/lượt lọc (không gọi Tcl cho từng ảnh); ô "Tìm" có debounce.
  * Tra cứu dòng theo khóa bằng dict (O(1)) thay vì duyệt toàn danh sách ở mỗi lần chấm.
  * Giải mã ảnh ở luồng nền + cache LRU + nạp trước ảnh kế/trước -> chuyển ảnh gần như tức thì.
  * Zoom/kéo chuột: chỉ cắt & resize đúng VÙNG ĐANG NHÌN (không resize cả ảnh khổng lồ); gộp sự kiện.
  * Resize khi thu nhỏ dùng reducing_gap (nhanh hơn ~2.5 lần).
  * Ghi JSON nhanh hơn (mỗi mục 1 dòng, encoder C), debounce 1 giây, khóa tương đối tính bằng chuỗi.

[SỬA] Lỗi hiển thị thiếu nhãn: các chip nhãn trước đây xếp bằng grid chung cột nên tràn ra ngoài khung
      và bị cắt ở mép phải. Nay mỗi hàng chip là một frame riêng (xem _build_viewer_panel / _layout_chips).

Phím tắt (không có tác dụng khi đang gõ trong ô nhập, bấm Esc để thoát ô nhập):
  D/1 ĐÚNG · S/2 SAI · X/3 LỖI NGHIÊM TRỌNG (tính là Sai) · U/0 bỏ chấm · ←/→ ảnh trước/sau
  N ảnh chưa chấm kế tiếp · M ghi chú (Enter lưu) · 4..9 nhãn 1..6 của folder · Ctrl+Z hoàn tác
Xem ảnh: lăn chuột zoom · kéo chuột trái di chuyển · Ctrl +/- zoom · Ctrl+0 vừa khung · Ctrl+1 100%

Dữ liệu: image_viewer_paths.json (folder đã ghim) · <folder ảnh>/image_review.json (kết quả + nhãn của folder đó)
         image_viewer_labels.json / image_viewer_reviews.json (bản cũ, chỉ đọc để chuyển/khôi phục dữ liệu)
"""

import csv
import json
import math
import os
import posixpath
import re
import shutil
import threading
import tkinter as tk
from bisect import bisect_right
from collections import OrderedDict
from concurrent.futures import CancelledError, ThreadPoolExecutor
from datetime import datetime
from functools import lru_cache
from tkinter import filedialog, messagebox, simpledialog, ttk

from PIL import Image, ImageOps, ImageTk

IMAGE_EXTS = (".jpg", ".jpeg", ".png", ".bmp", ".gif", ".webp", ".tif", ".tiff")
MIN_SCALE, MAX_SCALE = 0.05, 8.0
ZOOM_STEP = 1.25
MAX_SCAN = 50_000
CACHE_ITEMS = 4                 # số ảnh đã giải mã giữ trong RAM (ảnh đang xem + nạp trước)
CACHE_PIXELS = 160_000_000      # trần tổng số pixel trong cache
SAVE_DELAY_MS = 1000
FILTER_DELAY_MS = 200
CANVAS_HL = 5                   # độ dày viền highlight của canvas
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PATHS_FILE = os.path.join(BASE_DIR, "image_viewer_paths.json")
REVIEWS_FILE = os.path.join(BASE_DIR, "image_viewer_reviews.json")
LABELS_FILE = os.path.join(BASE_DIR, "image_viewer_labels.json")
REVIEW_FILENAME = "image_review.json"
REVIEW_VERSION = 4

CANVAS_BG = "#2b2b2b"
STATUS_FILTERS = ["Tất cả", "Chưa chấm", "Đúng", "Sai", "Nghiêm trọng", "Không có ảnh"]
LABEL_OPTS = ["Tất cả", "Có nhãn", "Chưa có nhãn"]
NOTE_OPTS = ["Tất cả", "Có ghi chú", "Chưa có ghi chú"]
SORT_OPTS = ["Mặc định", "Theo nhãn"]
LABEL_PREFIX = "# "
MAX_LABEL_HOTKEYS = 6
DIR_ALL = "(Tất cả thư mục)"
DIR_ROOT = "(chỉ thư mục gốc)"
MARKS = {"ok": ("✔", "#1a7f37"), "ng": ("✘", "#c2410c"), "crit": ("⚠", "#b00000"),
         "none": ("•", "#000000"), "missing": ("–", "#a0a0a0")}


# ----------------------------------------------------------------------------
# Hàm tiện ích
# ----------------------------------------------------------------------------
def natural_key(s):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s)]


@lru_cache(maxsize=300_000)
def path_sort_key(rel):
    """Gom theo thư mục (gốc trước), trong thư mục sắp xếp tự nhiên. Có cache vì được gọi lặp khi lưu."""
    d, _, b = rel.rpartition("/")
    return natural_key(d), natural_key(b)


def scan_images(root, recursive, limit=MAX_SCAN):
    """Trả về (danh sách đường dẫn tương đối dùng '/', có bị cắt do vượt giới hạn?)."""
    out, truncated = [], False
    if recursive:
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = [d for d in dirnames if not d.startswith(".")]
            rel_dir = os.path.relpath(dirpath, root)
            rel_dir = "" if rel_dir == "." else rel_dir.replace(os.sep, "/")
            for f in filenames:
                if f.lower().endswith(IMAGE_EXTS):
                    out.append(f"{rel_dir}/{f}" if rel_dir else f)
                    if len(out) >= limit:
                        truncated = True
                        break
            if truncated:
                break
    else:
        try:
            with os.scandir(root) as it:
                out = [e.name for e in it
                       if e.name.lower().endswith(IMAGE_EXTS) and e.is_file()]
        except OSError:
            out = []
    out.sort(key=path_sort_key)
    return out, truncated


def resolve_many(names, files):
    """name -> đường dẫn tương đối của ảnh khớp (hoặc None).
    Khớp chính xác theo: đường dẫn, tên file, tên không đuôi; sau đó khớp một phần
    (tìm trên một chuỗi gộp bằng str.find ở tốc độ C thay vì duyệt từng file)."""
    exact = {}
    lows = []
    for f in files:
        low = f.lower()
        lows.append(low)
        base = low.rsplit("/", 1)[-1]
        for k in (low, base, os.path.splitext(low)[0], os.path.splitext(base)[0]):
            exact.setdefault(k, f)
    blob, starts = None, None
    out = {}
    for n in names:
        k = n.strip().lower().replace("\\", "/")
        hit = exact.get(k)
        if not hit and k and "\n" not in k:
            if blob is None:  # dựng 1 lần, chỉ khi thật sự cần khớp một phần
                blob = "\n".join(lows)
                starts, p = [], 0
                for low in lows:
                    starts.append(p)
                    p += len(low) + 1
            i = blob.find(k)
            if i >= 0:
                hit = files[bisect_right(starts, i) - 1]
        out[n] = hit
    return out


def parse_names(text):
    seen, result = set(), []
    for part in re.split(r"[\r\n,;\t]+", text):
        part = part.strip().strip('"').strip("'")
        if part and part not in seen:
            seen.add(part)
            result.append(part)
    return result


def load_saved_paths():
    try:
        with open(PATHS_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        return [p for p in data if isinstance(p, str) and p.strip()]
    except (OSError, ValueError):
        return []


def save_saved_paths(paths):
    try:
        with open(PATHS_FILE, "w", encoding="utf-8") as f:
            json.dump(paths, f, ensure_ascii=False, indent=2)
        return True
    except OSError:
        return False


def norm_key(path):
    return os.path.normcase(os.path.normpath(os.path.abspath(path)))


def root_prefix(root):
    """Tiền tố khóa chuẩn hóa của mọi ảnh trong folder `root` (kết thúc bằng dấu phân cách)."""
    k = norm_key(root)
    return k if k.endswith(os.sep) else k + os.sep


def load_reviews():
    try:
        with open(REVIEWS_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        out = {}
        reviews = data.get("reviews")
        if isinstance(reviews, dict):
            out.update({k: v for k, v in reviews.items() if isinstance(v, dict)})
        old = data.get("folders")
        if isinstance(old, dict) and old:
            for fkey, files in old.items():
                if not isinstance(files, dict):
                    continue
                for fname, r in files.items():
                    if isinstance(r, dict):
                        out.setdefault(norm_key(os.path.join(fkey, fname)), r)
        return out
    except (OSError, ValueError, AttributeError, TypeError):
        return {}


def clean_prefix(p):
    return (p or "").strip().strip('"').strip("'").replace("\\", "/").rstrip("/")


def is_abs_path(p):
    return bool(re.match(r"^(?:[A-Za-z]:/|/)", p))


_OK_VALUES = {"ok", "correct", "true", "đúng", "dung", "pass"}
_NG_VALUES = {"ng", "wrong", "false", "sai", "fail"}


def _norm_verdict(v):
    if v is True:
        return "ok"
    if v is False:
        return "ng"
    s = str(v).strip().lower() if v is not None else ""
    return "ok" if s in _OK_VALUES else "ng" if s in _NG_VALUES else None


def clean_labels(v):
    if isinstance(v, str):
        v = re.split(r"[;,]", v)
    out, seen = [], set()
    if isinstance(v, (list, tuple)):
        for x in v:
            x = " ".join(str(x).split())[:40]
            if x and x.lower() not in seen:
                seen.add(x.lower())
                out.append(x)
    return out


def load_labels():
    try:
        with open(LABELS_FILE, "r", encoding="utf-8") as f:
            return clean_labels(json.load(f))
    except (OSError, ValueError):
        return []


def parse_label_list(data):
    return clean_labels(data.get("labels")) if isinstance(data, dict) else []


def clean_review(r):
    v = _norm_verdict(r.get("verdict", r.get("status")))
    crit = bool(r.get("critical"))
    if crit:
        v = "ng"
    note = str(r.get("note") or "")
    labels = clean_labels(r.get("labels", r.get("label")))
    if not v and not crit and not note and not labels:
        return None
    return {"verdict": v, "critical": crit, "labels": labels, "note": note,
            "ts": str(r.get("ts") or "")}


def parse_review_json(data):
    if not isinstance(data, dict):
        return "", {}
    root = data.get("root") if isinstance(data.get("root"), str) else ""
    if isinstance(data.get("reviews"), dict):
        src = data["reviews"]
    elif isinstance(data.get("folders"), dict):
        src = {}
        for fkey, files in data["folders"].items():
            if isinstance(files, dict):
                for fname, r in files.items():
                    src[f"{fkey}/{fname}"] = r
        root = ""
    else:
        src = data
    return root, {k: r for k, r in src.items() if isinstance(r, dict)}


def entry_rel(raw, pfx):
    k = str(raw).replace("\\", "/")
    if is_abs_path(k):
        kl, pl = k.lower(), pfx.lower()
        if not pfx or not (kl == pl or kl.startswith(pl + "/")):
            return None
        rel = k[len(pfx):]
    else:
        rel = k
    while rel.startswith("./"):
        rel = rel[2:]
    rel = rel.strip("/")
    if not rel or ".." in rel.split("/"):
        return None
    return rel


def read_text_file(path):
    for enc in ("utf-8-sig", "utf-16", "cp1258", "latin-1"):
        try:
            with open(path, "r", encoding=enc) as f:
                return f.read()
        except (UnicodeError, UnicodeDecodeError):
            continue
    return ""


def now_str():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def decode_image(path):
    """Mở + giải mã đầy đủ + xoay theo EXIF. Chạy được ở luồng nền."""
    img = Image.open(path)
    img.load()
    img = ImageOps.exif_transpose(img)
    if img.mode not in ("RGB", "RGBA", "L"):
        img = img.convert("RGBA")
    return img


class ImageCache:
    """Cache LRU các ảnh đã giải mã (an toàn đa luồng), giới hạn theo số ảnh và tổng pixel."""

    def __init__(self, max_items=CACHE_ITEMS, max_pixels=CACHE_PIXELS):
        self.max_items, self.max_pixels = max_items, max_pixels
        self._d = OrderedDict()
        self._lock = threading.Lock()

    def get(self, path):
        with self._lock:
            img = self._d.get(path)
            if img is not None:
                self._d.move_to_end(path)
            return img

    def has(self, path):
        with self._lock:
            return path in self._d

    def put(self, path, img):
        with self._lock:
            self._d[path] = img
            self._d.move_to_end(path)
            while len(self._d) > 1 and (
                    len(self._d) > self.max_items
                    or sum(i.size[0] * i.size[1] for i in self._d.values()) > self.max_pixels):
                self._d.popitem(last=False)

    def clear(self):
        with self._lock:
            self._d.clear()


# ----------------------------------------------------------------------------
# Ứng dụng
# ----------------------------------------------------------------------------
class ImageViewerApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Image Viewer + Benchmark")
        self.geometry("1280x920")
        self.minsize(960, 800)

        # Trạng thái ảnh / khung nhìn (zoom theo vùng nhìn)
        self.orig = None
        self.scale = 1.0
        self.fit_mode = True
        self.fit_up = False        # fit có được phóng to ảnh nhỏ hay không
        self.cx = self.cy = 0.0    # tâm khung nhìn, tọa độ ảnh gốc
        self._off = (0.0, 0.0)
        self._drag = None
        self._photo = None
        self._render_job = None

        # Nạp ảnh nền
        self.cache = ImageCache()
        self.pool = ThreadPoolExecutor(max_workers=2)
        self._pending = {}
        self._load_tok = 0
        self._last_step = 1

        # Quét folder nền
        self._scan_id = 0
        self._scanning = False

        # Nguồn ảnh
        self.root = ""
        self.files = []
        self.list_names = []
        self.all_names = []
        self.visible_names = []
        self.found = {}
        self.keys = {}
        self._uniq_keys = []       # khóa duy nhất (không None) của all_names
        self._missing = 0
        self._key_index = {}       # khóa -> các chỉ số trong visible_names
        self._last_sig = None
        self._filter_job = None

        self.saved_paths = load_saved_paths()

        self.legacy = load_reviews()
        self.reviews = {}
        self.label_catalog = []
        self.folder_legacy = []
        self.legacy_pool = load_labels()
        self._json_root_applied = ""
        self.cur_file = None
        self.cur_path = None
        self.cur_key = None
        self._note_key = None
        self.undo_stack = []
        self._save_job = None

        self.mode_var = tk.StringVar(value="folder")
        self.recursive_var = tk.BooleanVar(value=True)

        self._build_ui()
        self._bind_shortcuts()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self._refresh_label_filter()
        self.update_verdict_ui()
        self.update_stats()
        if self.current_folder():
            self.after(100, lambda: self.on_folder_changed(force=True))

    # ------------------------------------------------------------------ UI
    def _build_ui(self):
        form = ttk.Frame(self, padding=(12, 10, 12, 4))
        form.pack(fill="x")
        form.columnconfigure(1, weight=1)

        ttk.Label(form, text="Folder ảnh:").grid(row=0, column=0, sticky="w", pady=3)
        self.folder_var = tk.StringVar(
            value=self.saved_paths[0] if self.saved_paths else "")
        self.folder_combo = ttk.Combobox(form, textvariable=self.folder_var,
                                         values=self.saved_paths)
        self.folder_combo.grid(row=0, column=1, sticky="ew", padx=8)
        ttk.Button(form, text="Chọn...", command=self.browse_folder).grid(row=0, column=2)
        ttk.Button(form, text="📌 Ghim", command=self.pin_folder).grid(
            row=0, column=3, padx=(4, 0))
        ttk.Button(form, text="✖ Bỏ ghim", command=self.unpin_folder).grid(
            row=0, column=4, padx=(4, 0))
        self.folder_combo.bind("<Return>", lambda _e: (self.on_folder_changed(),
                                                       self.listbox.focus_set()))
        self.folder_combo.bind("<FocusOut>", lambda _e: self.on_folder_changed())
        self.folder_combo.bind("<<ComboboxSelected>>", lambda _e: (self.on_folder_changed(),
                                                                   self.listbox.focus_set()))

        ttk.Label(form, text="Mở nhanh theo tên:").grid(row=1, column=0, sticky="w", pady=3)
        self.name_var = tk.StringVar()
        name_entry = ttk.Entry(form, textvariable=self.name_var)
        name_entry.grid(row=1, column=1, sticky="ew", padx=8)
        ttk.Button(form, text="Mở ảnh", command=self.show_from_entry).grid(row=1, column=2)
        ttk.Label(form, text="(tùy chọn)", foreground="#888").grid(
            row=1, column=3, columnspan=2, sticky="w", padx=(6, 0))
        name_entry.bind("<Return>", lambda _e: self.show_from_entry())

        paned = ttk.PanedWindow(self, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=12, pady=8)
        left = ttk.Frame(paned, padding=(0, 0, 6, 0))
        right = ttk.Frame(paned)
        paned.add(left, weight=0)
        paned.add(right, weight=1)

        self._build_list_panel(left)
        self._build_viewer_panel(right)

        self.status_var = tk.StringVar(
            value="Chọn folder để liệt kê toàn bộ ảnh, hoặc import danh sách tên ảnh.")
        ttk.Label(self, textvariable=self.status_var, foreground="#555",
                  padding=(12, 0, 12, 8)).pack(fill="x")

    def _build_list_panel(self, parent):
        src = ttk.LabelFrame(parent, text="Nguồn ảnh", padding=(8, 4))
        src.pack(fill="x")
        ttk.Radiobutton(src, text="Tất cả ảnh trong folder", value="folder",
                        variable=self.mode_var, command=self.on_mode_changed,
                        takefocus=False).pack(anchor="w")
        r1 = ttk.Frame(src)
        r1.pack(fill="x", padx=(18, 0), pady=(0, 2))
        ttk.Checkbutton(r1, text="Gồm folder con", variable=self.recursive_var,
                        takefocus=False,
                        command=lambda: self.on_folder_changed(force=True)).pack(side="left")
        ttk.Button(r1, text="⟳ Quét lại", command=lambda: self.on_folder_changed(force=True)
                   ).pack(side="left", padx=(8, 0))
        ttk.Radiobutton(src, text="Theo danh sách tên ảnh", value="list",
                        variable=self.mode_var, command=self.on_mode_changed,
                        takefocus=False).pack(anchor="w")
        r2 = ttk.Frame(src)
        r2.pack(fill="x", padx=(18, 0))
        ttk.Button(r2, text="Import file...", command=self.import_list_file).pack(
            side="left", expand=True, fill="x")
        ttk.Button(r2, text="Dán", width=5, command=self.paste_list_dialog).pack(
            side="left", padx=3)
        ttk.Button(r2, text="Xóa", width=5, command=self.clear_list).pack(side="left")

        self.list_title = tk.StringVar(value="Ảnh (0)")
        ttk.Label(parent, textvariable=self.list_title,
                  font=("TkDefaultFont", 10, "bold")).pack(anchor="w", pady=(6, 2))

        fb = ttk.LabelFrame(parent, text="Bộ lọc", padding=(6, 3))
        fb.pack(fill="x", pady=(0, 4))
        fb.columnconfigure(1, weight=1)
        fb.columnconfigure(3, weight=1)
        self.filter_var = tk.StringVar()
        self.filter_var.trace_add("write", lambda *_: self._schedule_filter())  # debounce
        ttk.Label(fb, text="Tìm:").grid(row=0, column=0, sticky="w")
        ttk.Entry(fb, textvariable=self.filter_var).grid(
            row=0, column=1, columnspan=3, sticky="ew", pady=1)

        def combo(row, col, text, var, values):
            ttk.Label(fb, text=text).grid(row=row, column=col, sticky="w",
                                          padx=(0 if col == 0 else 6, 2))
            cb = ttk.Combobox(fb, textvariable=var, values=values, state="readonly", width=12)
            cb.grid(row=row, column=col + 1, sticky="ew", pady=1)
            cb.bind("<<ComboboxSelected>>", lambda _e: (self.apply_filter(), self.listbox.focus_set()))
            return cb

        self.status_filter = tk.StringVar(value=STATUS_FILTERS[0])
        combo(1, 0, "Loại:", self.status_filter, STATUS_FILTERS)
        self.dir_filter = tk.StringVar(value=DIR_ALL)
        self.dir_combo = combo(1, 2, "Thư mục:", self.dir_filter, [DIR_ALL, DIR_ROOT])
        self.label_filter = tk.StringVar(value=LABEL_OPTS[0])
        self.label_combo = combo(2, 0, "Nhãn:", self.label_filter, LABEL_OPTS)
        self.note_filter = tk.StringVar(value=NOTE_OPTS[0])
        combo(2, 2, "Ghi chú:", self.note_filter, NOTE_OPTS)
        self.sort_var = tk.StringVar(value=SORT_OPTS[0])
        combo(3, 0, "Xếp:", self.sort_var, SORT_OPTS)
        ttk.Button(fb, text="Xóa lọc", command=self.reset_filters).grid(
            row=3, column=2, columnspan=2, sticky="e", pady=1)

        lf = ttk.Frame(parent)
        lf.pack(fill="both", expand=True)
        lf.rowconfigure(0, weight=1)
        lf.columnconfigure(0, weight=1)
        self.listbox = tk.Listbox(lf, width=38, activestyle="none", exportselection=False)
        ys = ttk.Scrollbar(lf, orient="vertical", command=self.listbox.yview)
        xs = ttk.Scrollbar(lf, orient="horizontal", command=self.listbox.xview)
        self.listbox.configure(yscrollcommand=ys.set, xscrollcommand=xs.set)
        self.listbox.grid(row=0, column=0, sticky="nsew")
        ys.grid(row=0, column=1, sticky="ns")
        xs.grid(row=1, column=0, sticky="ew")
        self.listbox.bind("<<ListboxSelect>>", self.on_list_select)

        ttk.Label(parent, text="✔ đúng  ✘ sai  ⚠ nghiêm trọng  • chưa chấm  – không có ảnh",
                  foreground="#777").pack(anchor="w", pady=(4, 4))

        box = ttk.LabelFrame(parent, text="Thống kê", padding=(8, 4))
        box.pack(fill="x")
        box.columnconfigure(1, weight=1)
        self.stat_vars = {}
        rows = [("reviewed", "Đã chấm"), ("ok", "✔ Đúng"), ("ng", "✘ Sai"),
                ("crit", "⚠ Nghiêm trọng (⊂ Sai)"), ("pending", "• Chưa chấm"),
                ("missing", "– Không có ảnh")]
        for i, (key, label) in enumerate(rows):
            ttk.Label(box, text=label).grid(row=i, column=0, sticky="w")
            var = tk.StringVar(value="0")
            self.stat_vars[key] = var
            ttk.Label(box, textvariable=var, anchor="e").grid(row=i, column=1, sticky="e")
        self.progress = ttk.Progressbar(box, maximum=1, value=0)
        self.progress.grid(row=len(rows), column=0, columnspan=2, sticky="ew", pady=(4, 2))
        self.acc_var = tk.StringVar(value="Độ chính xác: —")
        ttk.Label(box, textvariable=self.acc_var,
                  font=("TkDefaultFont", 10, "bold")).grid(
            row=len(rows) + 1, column=0, columnspan=2, sticky="w")

        act = ttk.Frame(parent)
        act.pack(fill="x", pady=(6, 0))
        ttk.Button(act, text="Xuất CSV...", command=self.export_csv).pack(
            side="left", expand=True, fill="x")
        ttk.Button(act, text="Xóa hết chấm", command=self.clear_reviews).pack(
            side="left", padx=(4, 0))

        jb = ttk.LabelFrame(parent, text="File kết quả JSON", padding=(8, 4))
        jb.pack(fill="x", pady=(6, 0))
        ttk.Label(jb, text="Gốc đường dẫn trong JSON (trống = đường dẫn thật):").pack(anchor="w")
        jr = ttk.Frame(jb)
        jr.pack(fill="x", pady=(2, 2))
        self.json_root_var = tk.StringVar()
        jent = ttk.Entry(jr, textvariable=self.json_root_var)
        jent.pack(side="left", fill="x", expand=True)
        jent.bind("<Return>", lambda _e: (self.on_json_root_changed(), self.listbox.focus_set()))
        jent.bind("<FocusOut>", lambda _e: self.on_json_root_changed())
        ttk.Button(jr, text="Mặc định", command=self.reset_json_root).pack(side="left", padx=(4, 0))
        self.json_path_var = tk.StringVar(value="")
        ttk.Label(jb, textvariable=self.json_path_var, foreground="#777",
                  wraplength=320).pack(anchor="w")
        ttk.Button(jb, text="Import JSON...", command=self.import_json).pack(fill="x", pady=(4, 0))

    def _build_viewer_panel(self, parent):
        bar = ttk.Frame(parent)
        bar.pack(fill="x", pady=(0, 4))
        ttk.Button(bar, text="➖", width=4, command=self.zoom_out).pack(side="left")
        ttk.Button(bar, text="➕", width=4, command=self.zoom_in).pack(side="left", padx=3)
        ttk.Button(bar, text="Vừa khung", command=self.zoom_fit).pack(side="left")
        ttk.Button(bar, text="100%", width=6, command=self.zoom_actual).pack(side="left", padx=3)
        self.zoom_var = tk.StringVar(value="—")
        ttk.Label(bar, textvariable=self.zoom_var, width=8, anchor="e").pack(side="right")
        ttk.Label(bar, text="Zoom:").pack(side="right")

        rv = ttk.Frame(parent)
        rv.pack(fill="x", pady=(0, 4))

        def mkbtn(text, bg, cmd):
            return tk.Button(rv, text=text, bg=bg, fg="white", activebackground=bg,
                             activeforeground="white", relief="flat", padx=10, pady=5,
                             font=("TkDefaultFont", 10, "bold"), command=cmd, takefocus=0)

        mkbtn("✔ Đúng (D)", "#2e9e4f", lambda: self.set_verdict("ok")).pack(side="left")
        mkbtn("✘ Sai (S)", "#e07b00", lambda: self.set_verdict("ng")).pack(side="left", padx=4)
        mkbtn("⚠ Nghiêm trọng (X)", "#c40000", self.toggle_critical).pack(side="left")
        mkbtn("Bỏ chấm (U)", "#777777", self.clear_review).pack(side="left", padx=4)
        mkbtn("↶", "#555555", self.undo).pack(side="left")
        self.verdict_lbl = tk.Label(rv, text="—", width=22, font=("TkDefaultFont", 11, "bold"))
        self.verdict_lbl.pack(side="right")

        nr = ttk.Frame(parent)
        nr.pack(fill="x", pady=(0, 4))
        ttk.Label(nr, text="Ghi chú (M):").pack(side="left")
        self.note_var = tk.StringVar()
        self.note_entry = ttk.Entry(nr, textvariable=self.note_var)
        self.note_entry.pack(side="left", fill="x", expand=True, padx=4)
        self.note_entry.bind("<Return>", lambda _e: (self.save_note(), self.listbox.focus_set()))
        self.note_entry.bind("<FocusOut>", self.save_note)
        self.auto_next = tk.BooleanVar(value=True)
        self.hl_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(nr, text="Tự chuyển ảnh", variable=self.auto_next,
                        takefocus=False).pack(side="left", padx=(4, 0))
        ttk.Checkbutton(nr, text="Highlight lỗi nghiêm trọng", variable=self.hl_var,
                        takefocus=False, command=self.on_highlight_toggle).pack(
            side="left", padx=(8, 0))

        lr = ttk.Frame(parent)
        lr.pack(fill="x", pady=(0, 2))
        ttk.Label(lr, text="Nhãn của folder này (phím 4–9):").pack(side="left")
        ttk.Button(lr, text="＋ Thêm nhãn", command=self.add_label_dialog).pack(
            side="left", padx=(6, 0))
        ttk.Button(lr, text="⚙ Quản lý", command=self.manage_labels_dialog).pack(
            side="left", padx=(4, 0))
        self.chip_frame = ttk.Frame(parent)
        self.chip_frame.pack(fill="x", pady=(0, 4))
        self.chip_frame.bind("<Configure>", self._layout_chips)
        self.chip_widgets, self.chip_vars, self._chip_w = [], {}, 0
        self._chip_rows = []   # [SỬA] mỗi hàng chip là 1 frame riêng (thay cho grid chung cột)
        self._rebuild_chips()

        wrap = ttk.Frame(parent, relief="groove", borderwidth=1)
        wrap.pack(fill="both", expand=True)
        wrap.rowconfigure(0, weight=1)
        wrap.columnconfigure(0, weight=1)
        self.canvas = tk.Canvas(wrap, background=CANVAS_BG, highlightthickness=CANVAS_HL,
                                highlightbackground=CANVAS_BG, highlightcolor=CANVAS_BG)
        # Thanh cuộn điều khiển khung nhìn tự quản (không còn canvas scrollregion cả ảnh)
        self.hbar = ttk.Scrollbar(wrap, orient="horizontal",
                                  command=lambda *a: self._on_scroll(0, *a))
        self.vbar = ttk.Scrollbar(wrap, orient="vertical",
                                  command=lambda *a: self._on_scroll(1, *a))
        self.canvas.grid(row=0, column=0, sticky="nsew")
        self.vbar.grid(row=0, column=1, sticky="ns")
        self.hbar.grid(row=1, column=0, sticky="ew")

        ttk.Label(parent, foreground="#777", wraplength=800,
                  text="Phím: D/1 đúng · S/2 sai · X/3 nghiêm trọng · U/0 bỏ chấm · ←/→ chuyển ảnh · "
                       "N ảnh chưa chấm kế tiếp · 4–9 gắn nhãn · M ghi chú · Esc thoát ô nhập · Ctrl+Z hoàn tác"
                  ).pack(anchor="w", pady=(4, 0))

        self.canvas.bind("<ButtonPress-1>", self._on_press)
        self.canvas.bind("<B1-Motion>", self._on_drag)
        self.canvas.bind("<MouseWheel>", self.on_wheel)
        self.canvas.bind("<Button-4>", lambda e: self.zoom_in())
        self.canvas.bind("<Button-5>", lambda e: self.zoom_out())
        self.canvas.bind("<Configure>", self.on_canvas_resize)

    # ------------------------------------------------------------ Phím tắt
    def _typing(self):
        try:
            w = self.focus_get()
        except KeyError:
            return False
        if w is not None and w.winfo_toplevel() is not self:
            return True
        if isinstance(w, ttk.Combobox) and str(w.cget("state")) == "readonly":
            return False
        return isinstance(w, (tk.Entry, ttk.Entry, tk.Text))

    def _key_handler(self, fn):
        def handler(e):
            if (e.state & 0x4) or self._typing():
                return None
            fn()
            return "break"
        return handler

    def _bind_shortcuts(self):
        for seq in ("<Control-plus>", "<Control-equal>", "<Control-KP_Add>"):
            self.bind(seq, lambda e: self.zoom_in())
        for seq in ("<Control-minus>", "<Control-KP_Subtract>"):
            self.bind(seq, lambda e: self.zoom_out())
        self.bind("<Control-Key-0>", lambda e: self.zoom_fit())
        self.bind("<Control-Key-1>", lambda e: self.zoom_actual())

        keymap = {
            ("d", "D", "1", "KP_1"): lambda: self.set_verdict("ok"),
            ("s", "S", "2", "KP_2"): lambda: self.set_verdict("ng"),
            ("x", "X", "3", "KP_3"): self.toggle_critical,
            ("u", "U", "0", "KP_0"): self.clear_review,
            ("n", "N"): self.next_unreviewed,
            ("m", "M"): self.focus_note,
            ("Right",): lambda: self.nav(1),
            ("Left",): lambda: self.nav(-1),
        }
        for i in range(MAX_LABEL_HOTKEYS):
            keymap[(str(4 + i), f"KP_{4 + i}")] = (lambda i=i: self.toggle_label_index(i))
        for keys, fn in keymap.items():
            handler = self._key_handler(fn)
            for k in keys:
                self.bind_all(f"<KeyPress-{k}>", handler)
        self.bind_all("<Control-z>", lambda e: None if self._typing() else (self.undo(), "break")[1])
        self.bind_all("<Escape>", lambda e: self.listbox.focus_set())

    def _take_focus(self):
        try:
            self.listbox.focus_set()
        except tk.TclError:
            pass

    def focus_note(self):
        if self.cur_key:
            self.note_entry.focus_set()
            self.note_entry.selection_range(0, "end")

    # ------------------------------------------------------------ Folder
    def browse_folder(self):
        path = filedialog.askdirectory(title="Chọn folder chứa ảnh")
        if path:
            self.folder_var.set(path)
            self.on_folder_changed()
            self._take_focus()

    def pin_folder(self):
        folder = self.current_folder()
        if not folder or not os.path.isdir(folder):
            return self.set_status("⚠ Folder không tồn tại, không thể ghim.")
        folder = os.path.normpath(folder)
        if any(os.path.normcase(p) == os.path.normcase(folder) for p in self.saved_paths):
            return self.set_status("Folder này đã được ghim rồi.")
        self.saved_paths.append(folder)
        self._update_saved_paths(f"📌 Đã ghim: {folder}")

    def unpin_folder(self):
        folder = os.path.normcase(os.path.normpath(self.current_folder() or "."))
        remain = [p for p in self.saved_paths
                  if os.path.normcase(os.path.normpath(p)) != folder]
        if len(remain) == len(self.saved_paths):
            return self.set_status("Folder hiện tại chưa được ghim.")
        self.saved_paths = remain
        self._update_saved_paths("Đã bỏ ghim folder.")

    def _update_saved_paths(self, msg):
        self.folder_combo.configure(values=self.saved_paths)
        if save_saved_paths(self.saved_paths):
            self.set_status(msg)
        else:
            self.set_status("⚠ Không ghi được file lưu danh sách folder (kiểm tra quyền ghi).")

    def current_folder(self):
        return self.folder_var.get().strip().strip('"')

    def on_folder_changed(self, force=False):
        folder = self.current_folder()
        sig = (norm_key(folder) if folder else "", bool(self.recursive_var.get()))
        if not force and sig == self._last_sig:
            return
        self._last_sig = sig
        self.rescan()

    def rescan(self):
        """Quét folder ở luồng nền; khi xong mới nạp kết quả + dựng danh sách (giao diện không bị treo)."""
        self.save_note()
        if self._save_job:  # lưu nốt vào folder cũ (cùng danh mục nhãn cũ) trước khi chuyển
            self.after_cancel(self._save_job)
            self.flush_save()
        folder = self.current_folder()
        new_root = os.path.abspath(folder) if folder and os.path.isdir(folder) else ""
        changed = new_root != self.root
        if changed:
            self.undo_stack.clear()
            self.cur_file = self.cur_key = self.cur_path = None
            self._note_key = None
            self.note_var.set("")
            self.clear_image()
        self.cache.clear()
        if not new_root:
            self._scan_id += 1
            self._scanning = False
            self.root, self.files = "", []
            self._set_json_root("")
            self.json_path_var.set("")
            self.label_catalog, self.folder_legacy = [], []
            self._rebuild_chips()
            self._refresh_label_filter()
            self.set_status("⚠ Folder không tồn tại, hãy kiểm tra lại đường dẫn."
                            if folder else "Hãy chọn folder chứa ảnh.")
            self.rebuild_items()
            self.jump_first_unreviewed()
            return
        self.root = new_root
        if changed:  # xóa danh sách + nhãn của folder cũ trong lúc chờ quét
            self.files = []
            self.label_catalog, self.folder_legacy = [], []
            self._rebuild_chips()
            self._refresh_label_filter()
            self.rebuild_items()
            self.update_verdict_ui()
        self.set_status("⏳ Đang quét ảnh...")
        self._scan_id += 1
        sid, recursive, root = self._scan_id, bool(self.recursive_var.get()), self.root
        self._scanning = True
        box = {}

        def work():
            try:
                box["r"] = scan_images(root, recursive)
            except Exception:
                box["r"] = ([], False)

        t = threading.Thread(target=work, daemon=True)
        t.start()

        def poll():
            if sid != self._scan_id:
                return  # đã có lượt quét mới hơn
            if t.is_alive():
                self.after(40, poll)
                return
            self._scanning = False
            self._finish_scan(*box.get("r", ([], False)), recursive)

        self.after(40, poll)

    def _finish_scan(self, files, truncated, recursive):
        self.files = files
        loaded = self.load_folder_reviews()
        msg = f"Đã quét {len(self.files)} ảnh" + (" (gồm folder con)." if recursive else ".")
        if truncated:
            msg += f" ⚠ Dừng ở giới hạn {MAX_SCAN} ảnh."
        if loaded:
            msg += f" Đã nạp {loaded} kết quả chấm từ {REVIEW_FILENAME}."
        msg += f" Nhãn của folder này: {len(self.label_catalog)}."
        if self.folder_legacy:
            msg += (f" (còn {len(self.folder_legacy)} nhãn cũ chưa dùng: "
                    f"⚙ Quản lý → Khôi phục nhãn cũ)")
        self.set_status(msg)
        self.rebuild_items()
        self.jump_first_unreviewed()

    # ------------------------------------------------------------ Danh sách
    def on_mode_changed(self):
        if self.mode_var.get() == "list" and not self.list_names:
            self.mode_var.set("folder")
            return self.set_status("Chưa có danh sách: bấm 'Import file...' hoặc 'Dán' để nạp tên ảnh.")
        self.filter_var.set("")
        self.rebuild_items()
        self.jump_first_unreviewed()
        self._take_focus()

    def import_list_file(self):
        path = filedialog.askopenfilename(
            title="Chọn file danh sách tên ảnh",
            filetypes=[("Text / CSV", "*.txt *.csv *.lst"), ("Tất cả", "*.*")])
        if not path:
            return
        names = parse_names(read_text_file(path))
        if not names:
            return messagebox.showwarning("Danh sách rỗng", "Không đọc được tên ảnh nào trong file.")
        self.set_list(names)
        self.set_status(f"Đã import {len(names)} tên ảnh từ {os.path.basename(path)}.")

    def paste_list_dialog(self):
        dlg = tk.Toplevel(self)
        dlg.title("Dán danh sách tên ảnh")
        dlg.geometry("360x420")
        dlg.transient(self)
        ttk.Label(dlg, text="Mỗi tên ảnh một dòng (hoặc cách nhau bằng dấu phẩy):",
                  padding=8).pack(anchor="w")
        text = tk.Text(dlg, wrap="none")
        text.pack(fill="both", expand=True, padx=8)
        text.focus_set()

        def ok():
            names = parse_names(text.get("1.0", "end"))
            if names:
                self.set_list(names)
                self.set_status(f"Đã nạp {len(names)} tên ảnh.")
            dlg.destroy()

        ttk.Button(dlg, text="OK", command=ok).pack(pady=8)

    def set_list(self, names):
        self.list_names = names
        self.mode_var.set("list")
        self.filter_var.set("")
        self.rebuild_items()
        self.jump_first_unreviewed()
        self._take_focus()

    def clear_list(self):
        if not self.list_names:
            return
        self.list_names = []
        self.mode_var.set("folder")
        self.rebuild_items()
        self.jump_first_unreviewed()
        self._take_focus()
        self.set_status("Đã xóa danh sách, quay về chế độ xem tất cả ảnh trong folder.")

    def rebuild_items(self):
        """Dựng lại các mục làm việc theo chế độ hiện tại (folder / danh sách)."""
        if self.mode_var.get() == "list" and self.list_names:
            names = list(self.list_names)
            self.found = resolve_many(names, self.files)
        else:
            self.mode_var.set("folder")
            names = list(self.files)
            self.found = {n: n for n in names}
        self.all_names = names

        # Khóa chuẩn hóa: tính tiền tố 1 lần rồi nối chuỗi (không gọi abspath/normpath cho từng ảnh)
        base = root_prefix(self.root) if self.root else ""
        sep = os.sep
        ncase = os.path.normcase
        keys, uniq, seen, missing = {}, [], set(), 0
        for n, f in self.found.items():
            if not f:
                keys[n] = None
                missing += 1
                continue
            k = ncase(base + (f.replace("/", sep) if sep != "/" else f))
            keys[n] = k
            if k not in seen:
                seen.add(k)
                uniq.append(k)
        self.keys, self._uniq_keys, self._missing = keys, uniq, missing

        dirs = {f.rpartition("/")[0] for f in self.found.values() if f and "/" in f}
        all_dirs = set()
        for d in dirs:
            while d and d not in all_dirs:
                all_dirs.add(d)
                d = d.rpartition("/")[0]
        vals = [DIR_ALL, DIR_ROOT] + sorted(all_dirs, key=natural_key)
        self.dir_combo.configure(values=vals)
        if self.dir_filter.get() not in vals:
            self.dir_filter.set(DIR_ALL)

        self.apply_filter()
        self.update_stats()

    def jump_first_unreviewed(self):
        self.save_note()
        if not self.visible_names:
            self.clear_image()
            self.cur_file = self.cur_key = self.cur_path = None
            self._sync_note()
            self.update_verdict_ui()
            return
        idx = next((i for i, n in enumerate(self.visible_names)
                    if self.status_of(n) == "none"), 0)
        self.select_index(idx)

    @staticmethod
    def _status(k, r):
        if not k:
            return "missing"
        if not r:
            return "none"
        if r.get("critical"):
            return "crit"
        return r.get("verdict") or "none"

    def status_of(self, name):
        k = self.keys.get(name)
        return self._status(k, self.reviews.get(k) if k else None)

    def _review_of(self, name):
        k = self.keys.get(name)
        return self.reviews.get(k) if k else None

    def _filter_state(self):
        """Đọc mọi biến lọc đúng 1 lần (mỗi .get() là một lệnh Tcl)."""
        return (self.status_filter.get(), self.note_filter.get(),
                self.label_filter.get(), self.dir_filter.get())

    def _passes(self, name, st, r, flt):
        smode, nmode, lmode, dsel = flt
        if smode != STATUS_FILTERS[0]:
            if not {
                "Chưa chấm": st == "none",
                "Đúng": st == "ok",
                "Sai": st in ("ng", "crit"),
                "Nghiêm trọng": st == "crit",
                "Không có ảnh": st == "missing",
            }.get(smode, True):
                return False
        if nmode != NOTE_OPTS[0] and bool(r and r.get("note")) != (nmode == NOTE_OPTS[1]):
            return False
        if lmode != LABEL_OPTS[0]:
            labs = (r or {}).get("labels") or []
            if lmode == LABEL_OPTS[1]:
                if not labs:
                    return False
            elif lmode == LABEL_OPTS[2]:
                if labs:
                    return False
            elif lmode.startswith(LABEL_PREFIX) and lmode[len(LABEL_PREFIX):] not in labs:
                return False
        if dsel != DIR_ALL:
            rel = self.found.get(name)
            if not rel:
                return False
            d = rel.rpartition("/")[0]
            if dsel == DIR_ROOT:
                return d == ""
            return d == dsel or d.startswith(dsel + "/")
        return True

    def reset_filters(self):
        self.filter_var.set("")
        self.status_filter.set(STATUS_FILTERS[0])
        self.dir_filter.set(DIR_ALL)
        self.label_filter.set(LABEL_OPTS[0])
        self.note_filter.set(NOTE_OPTS[0])
        self.sort_var.set(SORT_OPTS[0])
        self.apply_filter()
        self._take_focus()

    def _filters_neutral(self):
        return (self.status_filter.get() == STATUS_FILTERS[0]
                and self.label_filter.get() == LABEL_OPTS[0]
                and self.note_filter.get() == NOTE_OPTS[0]
                and self.sort_var.get() == SORT_OPTS[0]
                and not self.filter_var.get().strip())

    def _style_row(self, i, st, hl):
        """Chỉ tô màu khi cần: dòng 'chưa chấm' dùng màu mặc định (đen) nên bỏ qua."""
        if st == "none":
            return
        if st == "crit" and hl:
            self.listbox.itemconfig(i, foreground=MARKS[st][1], background="#ffd6d6")
        else:
            self.listbox.itemconfig(i, foreground=MARKS[st][1])

    @staticmethod
    def _row_text(name, st, r):
        t = f"{MARKS[st][0]}  {name}"
        if r:
            if r.get("note"):
                t += "  ✎"
            if r.get("labels"):
                t += "  [" + ", ".join(r["labels"]) + "]"
        return t

    def _schedule_filter(self):
        if self._filter_job:
            self.after_cancel(self._filter_job)
        self._filter_job = self.after(FILTER_DELAY_MS, self.apply_filter)

    def apply_filter(self):
        if self._filter_job:
            self.after_cancel(self._filter_job)
            self._filter_job = None
        keyword = self.filter_var.get().strip().lower()
        flt = self._filter_state()
        hl = self.hl_var.get()
        sort_by_label = self.sort_var.get() == SORT_OPTS[1]
        reviews, keys = self.reviews, self.keys
        no_filter = (flt[0] == STATUS_FILTERS[0] and flt[1] == NOTE_OPTS[0]
                     and flt[2] == LABEL_OPTS[0] and flt[3] == DIR_ALL)

        items = []  # (name, status, review)
        for n in self.all_names:
            k = keys.get(n)
            r = reviews.get(k) if k else None
            st = self._status(k, r)
            if keyword:
                hay = n.lower() if not r else \
                    f"{n} {r.get('note', '')} {' '.join(r.get('labels') or [])}".lower()
                if keyword not in hay:
                    continue
            if not no_filter and not self._passes(n, st, r, flt):
                continue
            items.append((n, st, r))

        if sort_by_label:  # gom các ảnh cùng nhãn lại với nhau
            idx = {l: i for i, l in enumerate(self.label_catalog)}
            none_rank = len(idx) + 1

            def rank(it):
                labs = (it[2] or {}).get("labels") or []
                return min((idx.get(l, len(idx)) for l in labs), default=none_rank)

            items.sort(key=rank)

        self.visible_names = [it[0] for it in items]
        kidx = {}
        for i, (n, _st, _r) in enumerate(items):
            k = keys.get(n)
            if k:
                kidx.setdefault(k, []).append(i)
        self._key_index = kidx

        yv = self.listbox.yview()[0]
        self.listbox.delete(0, "end")
        if items:
            self.listbox.insert("end", *[self._row_text(n, st, r) for n, st, r in items])
            for i, (_n, st, _r) in enumerate(items):
                self._style_row(i, st, hl)
        self.listbox.yview_moveto(yv)
        total, shown = len(self.all_names), len(self.visible_names)
        extra = f"  –  hiện {shown}" if shown != total else ""
        self.list_title.set(f"Ảnh ({total}){extra}")

    def _update_row(self, i):
        was_sel = i in self.listbox.curselection()
        n = self.visible_names[i]
        k = self.keys.get(n)
        r = self.reviews.get(k) if k else None
        st = self._status(k, r)
        self.listbox.delete(i)
        self.listbox.insert(i, self._row_text(n, st, r))
        self._style_row(i, st, self.hl_var.get())
        if was_sel:
            self.listbox.selection_set(i)

    def _refresh_list_for(self, key):
        """Cập nhật danh sách sau khi một ảnh đổi kết quả (chỉ đúng dòng đổi nếu bộ lọc không phụ thuộc kết quả)."""
        if self._filters_neutral():
            for i in self._key_index.get(key, ()):
                self._update_row(i)
        else:
            self.apply_filter()

    def on_list_select(self, _event=None):
        sel = self.listbox.curselection()
        if not sel:
            return
        name = self.visible_names[sel[0]]
        self.name_var.set(name)
        self.show_image(name)

    def select_index(self, i):
        self.listbox.selection_clear(0, "end")
        self.listbox.selection_set(i)
        self.listbox.activate(i)
        self.listbox.see(i)
        self.on_list_select()

    def _index_of_key(self, key):
        lst = self._key_index.get(key)
        return lst[0] if lst else None

    def _cur_index(self):
        sel = self.listbox.curselection()
        return sel[0] if sel else None

    def nav(self, step):
        if not self.visible_names:
            return
        i = self._cur_index()
        if i is None:
            i = -1 if step > 0 else len(self.visible_names)
        j = max(0, min(len(self.visible_names) - 1, i + step))
        if j != i:
            self._last_step = 1 if step > 0 else -1
            self.select_index(j)

    def next_unreviewed(self):
        n = len(self.visible_names)
        if not n:
            return
        i = self._cur_index()
        start = (i + 1) if i is not None else 0
        for k in range(n):
            j = (start + k) % n
            if self.status_of(self.visible_names[j]) == "none":
                return self.select_index(j)
        self.set_status("🎉 Không còn ảnh chưa chấm trong danh sách đang hiện.")

    # ------------------------------------------------------------ Chấm điểm
    def _cur_review(self):
        return self.reviews.get(self.cur_key) if self.cur_key else None

    def _push_undo(self):
        old = self.reviews.get(self.cur_key)
        self.undo_stack.append((self.cur_key, dict(old) if old else None))
        del self.undo_stack[:-300]

    def _ensure(self):
        return self.reviews.setdefault(
            self.cur_key, {"verdict": None, "critical": False, "labels": [], "note": "",
                           "path": self.cur_path})

    def _cleanup(self, key):
        r = self.reviews.get(key)
        if (r and not r.get("verdict") and not r.get("critical") and not r.get("note")
                and not r.get("labels")):
            self.reviews.pop(key, None)

    def _need_image(self):
        if not self.cur_key:
            self.set_status("⚠ Chưa có ảnh nào đang mở để chấm.")
            return False
        self.save_note()
        return True

    def set_verdict(self, verdict):
        if not self._need_image():
            return
        self._push_undo()
        r = self._ensure()
        r["verdict"] = verdict
        if verdict == "ok":
            r["critical"] = False
        r["ts"] = now_str()
        self._after_change(advance=True)

    def toggle_critical(self):
        if not self._need_image():
            return
        self._push_undo()
        r = self._ensure()
        if r.get("critical"):
            r["critical"] = False
            advance = False
        else:
            r["critical"] = True
            r["verdict"] = "ng"
            advance = True
        r["ts"] = now_str()
        self._after_change(advance=advance)

    def clear_review(self):
        if not self._need_image() or not self._cur_review():
            return
        self._push_undo()
        r = self._ensure()
        r["verdict"], r["critical"] = None, False
        self._cleanup(self.cur_key)
        self._after_change(advance=False)

    def undo(self):
        if not self.undo_stack:
            return self.set_status("Không có thao tác nào để hoàn tác.")
        self._take_focus()
        key, old = self.undo_stack.pop()
        if old is None:
            self.reviews.pop(key, None)
        else:
            self.reviews[key] = old
        self._schedule_save()
        self._refresh_list_for(key)
        self.update_stats()
        if key == self.cur_key:
            self._sync_note()
            self.update_verdict_ui()
        else:
            idx = self._index_of_key(key)
            if idx is not None:
                self.select_index(idx)
        self.set_status("↶ Đã hoàn tác.")

    def _after_change(self, advance):
        self._take_focus()
        self._schedule_save()
        cur = self.cur_key
        old_i = self._cur_index()
        self._refresh_list_for(cur)
        self.update_stats()
        self.update_verdict_ui()

        idx = self._index_of_key(cur)
        if advance and self.auto_next.get() and self.visible_names:
            target = idx + 1 if idx is not None else (old_i if old_i is not None else 0)
            if 0 <= target < len(self.visible_names):
                self._last_step = 1
                return self.select_index(target)
            if idx is None:
                return self.select_index(len(self.visible_names) - 1)
            self.set_status("Đã tới cuối danh sách.")
        if idx is not None:
            self.listbox.selection_set(idx)
            self.listbox.activate(idx)
            self.listbox.see(idx)

    # --- Ghi chú
    def _sync_note(self):
        r = self._cur_review()
        self._note_key = self.cur_key
        self.note_var.set((r or {}).get("note", ""))

    def save_note(self, _event=None):
        k = self._note_key
        if not k:
            return
        text = self.note_var.get().strip()
        r = self.reviews.get(k)
        if (r or {}).get("note", "") == text:
            return
        if r is None:
            r = self.reviews[k] = {"verdict": None, "critical": False, "labels": [],
                                   "path": self.cur_path if k == self.cur_key else ""}
        r["note"] = text
        r["ts"] = now_str()
        self._cleanup(k)
        self._schedule_save()

    # --- Nhãn (label) theo từng folder
    def _root_keys(self):
        if not self.root:
            return []
        prefix = root_prefix(self.root)
        return [k for k in self.reviews if k.startswith(prefix)]

    def _set_folder_catalog(self, data=None):
        declared, saved_legacy, is_v4 = [], [], False
        if isinstance(data, dict):
            declared = parse_label_list(data)
            saved_legacy = clean_labels(data.get("legacy_labels"))
            try:
                is_v4 = int(data.get("version") or 0) >= REVIEW_VERSION
            except (TypeError, ValueError):
                is_v4 = False

        # Chỉ sắp xếp các khóa CÓ nhãn (thường rất ít) thay vì mọi khóa
        keys = sorted((k for k in self._root_keys() if self.reviews[k].get("labels")),
                      key=natural_key)
        used, seen = [], set()
        for k in keys:
            for l in (self.reviews[k].get("labels") or []):
                if l.lower() not in seen:
                    seen.add(l.lower())
                    used.append(l)

        catalog = list(declared) if is_v4 else [l for l in declared if l.lower() in seen]
        cat_low = {l.lower() for l in catalog}
        for l in used:
            if l.lower() not in cat_low:
                catalog.append(l)
                cat_low.add(l.lower())

        legacy, leg_low = [], set()
        for l in saved_legacy + ([] if is_v4 else declared):
            if l.lower() not in cat_low and l.lower() not in leg_low:
                leg_low.add(l.lower())
                legacy.append(l)

        self.label_catalog, self.folder_legacy = catalog, legacy
        for k in keys:
            r = self.reviews[k]
            r["labels"] = clean_labels([self._canon_label(l) for l in r["labels"]])
        self._rebuild_chips()
        self._refresh_label_filter()

    def _canon_label(self, name):
        name = " ".join(str(name).split())[:40]
        for l in self.label_catalog:
            if l.lower() == name.lower():
                return l
        return name

    def add_label(self, name):
        name = " ".join(str(name).split())[:40]
        if not name:
            return None
        for l in self.label_catalog:
            if l.lower() == name.lower():
                return l
        self.label_catalog.append(name)
        self.folder_legacy = [l for l in self.folder_legacy if l.lower() != name.lower()]
        self._labels_changed()
        return name

    def _labels_changed(self):
        self._schedule_save()
        self._rebuild_chips()
        self._refresh_label_filter()

    def _absorb_labels(self, mapped, extra=()):
        changed = False
        used = [l for r in mapped.values() for l in (r.get("labels") or [])]
        for name in list(extra) + used:
            c = self._canon_label(name)
            if c and c not in self.label_catalog:
                self.label_catalog.append(c)
                changed = True
        for r in mapped.values():
            if r.get("labels"):
                r["labels"] = clean_labels([self._canon_label(l) for l in r["labels"]])
        if changed:
            self._labels_changed()

    def _refresh_label_filter(self):
        vals = LABEL_OPTS + [LABEL_PREFIX + l for l in self.label_catalog]
        self.label_combo.configure(values=vals)
        if self.label_filter.get() not in vals:
            self.label_filter.set(LABEL_OPTS[0])
            self.apply_filter()

    def _rebuild_chips(self):
        for w in self.chip_widgets:
            w.destroy()
        self.chip_widgets, self.chip_vars = [], {}
        for i, l in enumerate(self.label_catalog):
            var = tk.BooleanVar(value=False)
            text = f"{4 + i}·{l}" if i < MAX_LABEL_HOTKEYS else l
            cb = ttk.Checkbutton(self.chip_frame, text=text, variable=var, style="Toolbutton",
                                 takefocus=False, command=lambda lab=l: self.toggle_label(lab))
            self.chip_widgets.append(cb)
            self.chip_vars[l] = var
        self._layout_chips(force=True)
        self._sync_chips()

    def _layout_chips(self, event=None, force=False):
        """Xếp chip nhãn theo hàng; mỗi hàng là 1 frame riêng.
        [SỬA 2] Chip được tạo TRƯỚC frame hàng nên bị frame hàng (tạo sau) che mất
        -> phải lift() chip lên trên frame hàng sau khi pack."""
        width = self.chip_frame.winfo_width()
        if width < 50:
            width = 700
        if not force and width == self._chip_w:
            return
        self._chip_w = width
        for w in self.chip_widgets:
            w.pack_forget()
        for f in self._chip_rows:
            f.destroy()
        self._chip_rows = []
        cur, x = None, 0
        for w in self.chip_widgets:
            rw = w.winfo_reqwidth() + 6
            if cur is None or (x and x + rw > width):
                cur = ttk.Frame(self.chip_frame)
                cur.pack(fill="x", anchor="w")
                self._chip_rows.append(cur)
                x = 0
            w.pack(in_=cur, side="left", padx=2, pady=1)
            w.lift(cur)          # <-- dòng quan trọng: đưa chip lên trên frame hàng
            x += rw

    def _sync_chips(self):
        r = self._cur_review()
        labs = set((r or {}).get("labels") or [])
        for l, var in self.chip_vars.items():
            var.set(l in labs)
        for w in self.chip_widgets:
            w.state(["!disabled"] if self.cur_key else ["disabled"])

    def toggle_label_index(self, i):
        if i < len(self.label_catalog):
            self.toggle_label(self.label_catalog[i])

    def toggle_label(self, label):
        if not self._need_image():
            return self._sync_chips()
        self._push_undo()
        r = self._ensure()
        labs = list(r.get("labels") or [])
        if label in labs:
            labs.remove(label)
        else:
            labs.append(label)
        r["labels"] = labs
        r["ts"] = now_str()
        self._cleanup(self.cur_key)
        self._after_change(advance=False)

    def add_label_dialog(self):
        if not self.root or self._scanning:
            return self.set_status("⚠ Hãy chọn folder ảnh (và chờ quét xong) trước khi thêm nhãn.")
        name = simpledialog.askstring("Thêm nhãn", "Tên nhãn cho folder này (vd. mờ nhòe, sai vị trí):",
                                      parent=self)
        label = self.add_label(name) if name else None
        if label and self.cur_key and label not in ((self._cur_review() or {}).get("labels") or []):
            self.toggle_label(label)
        self._take_focus()

    def rename_label(self, old, new):
        new = " ".join(new.split())[:40]
        if not new or new == old or old not in self.label_catalog:
            return
        target = next((l for l in self.label_catalog if l.lower() == new.lower() and l != old), None)
        final = target or new
        i = self.label_catalog.index(old)
        if target:
            self.label_catalog.pop(i)
        else:
            self.label_catalog[i] = final
        for k in self._root_keys():
            r = self.reviews[k]
            if r.get("labels") and old in r["labels"]:
                r["labels"] = clean_labels([final if l == old else l for l in r["labels"]])
        self._finish_label_edit()

    def delete_label(self, name):
        if name in self.label_catalog:
            self.label_catalog.remove(name)
        for k in self._root_keys():
            r = self.reviews[k]
            if r.get("labels") and name in r["labels"]:
                r["labels"] = [l for l in r["labels"] if l != name]
                self._cleanup(k)
        self._finish_label_edit()

    def _finish_label_edit(self):
        self.undo_stack.clear()
        self._labels_changed()
        self.apply_filter()
        self.update_stats()
        self.update_verdict_ui()

    def manage_labels_dialog(self):
        if not self.root or self._scanning:
            return self.set_status("⚠ Hãy chọn folder ảnh (và chờ quét xong) trước khi quản lý nhãn.")
        dlg = tk.Toplevel(self)
        dlg.title("Quản lý nhãn của folder này")
        dlg.geometry("400x500")
        dlg.transient(self)
        dlg.grab_set()
        ttk.Label(dlg, padding=8, wraplength=370,
                  text=f"Folder: {self.root}\n"
                       "Nhãn chỉ áp dụng cho folder này. Thứ tự trong danh sách quyết định phím tắt: "
                       "6 nhãn đầu dùng phím 4–9. Số ảnh tính trên các ảnh đang liệt kê."
                  ).pack(anchor="w")
        lb = tk.Listbox(dlg, exportselection=False, activestyle="none")
        lb.pack(fill="both", expand=True, padx=8)
        var = tk.StringVar()
        row = ttk.Frame(dlg, padding=(8, 6, 8, 0))
        row.pack(fill="x")
        ent = ttk.Entry(row, textvariable=var)
        ent.pack(side="left", fill="x", expand=True)

        def counts():
            c = {}
            for k in self._uniq_keys:
                for l in (self.reviews.get(k) or {}).get("labels") or []:
                    c[l] = c.get(l, 0) + 1
            return c

        def refresh(sel=None):
            c = counts()
            lb.delete(0, "end")
            for i, l in enumerate(self.label_catalog):
                hk = f"[{4 + i}] " if i < MAX_LABEL_HOTKEYS else "      "
                lb.insert("end", f"{hk}{l}   ({c.get(l, 0)} ảnh)")
            if sel is not None and 0 <= sel < len(self.label_catalog):
                lb.selection_set(sel)
                lb.see(sel)

        def current():
            s = lb.curselection()
            return s[0] if s else None

        def do_add(_e=None):
            label = self.add_label(var.get())
            var.set("")
            refresh(self.label_catalog.index(label) if label else None)

        def do_rename():
            i = current()
            if i is None:
                return
            old = self.label_catalog[i]
            new = simpledialog.askstring("Đổi tên nhãn", f"Tên mới cho '{old}':",
                                         initialvalue=old, parent=dlg)
            if new:
                self.rename_label(old, new)
                refresh(min(i, len(self.label_catalog) - 1))

        def do_delete():
            i = current()
            if i is None:
                return
            old = self.label_catalog[i]
            if messagebox.askyesno("Xóa nhãn",
                                   f"Xóa nhãn '{old}' khỏi danh mục và khỏi mọi ảnh đã gắn "
                                   f"trong folder này?", parent=dlg):
                self.delete_label(old)
                refresh(min(i, len(self.label_catalog) - 1))

        def do_move(step):
            i = current()
            if i is None:
                return
            j = i + step
            if 0 <= j < len(self.label_catalog):
                cat = self.label_catalog
                cat[i], cat[j] = cat[j], cat[i]
                self._labels_changed()
                refresh(j)

        def do_restore():
            cat_low = {l.lower() for l in self.label_catalog}
            cands, seen = [], set()
            for l in self.folder_legacy + self.legacy_pool:
                if l.lower() not in cat_low and l.lower() not in seen:
                    seen.add(l.lower())
                    cands.append(l)
            if not cands:
                return messagebox.showinfo("Khôi phục nhãn cũ",
                                           "Không có nhãn cũ nào để khôi phục.", parent=dlg)
            sub = tk.Toplevel(dlg)
            sub.title("Khôi phục nhãn cũ")
            sub.geometry("360x400")
            sub.transient(dlg)
            sub.grab_set()
            ttk.Label(sub, padding=8, wraplength=330,
                      text="Các nhãn từng tạo ở folder khác / bản cũ. Chọn nhãn muốn thêm vào "
                           "folder này (Ctrl / Shift để chọn nhiều):").pack(anchor="w")
            lb2 = tk.Listbox(sub, selectmode="extended", exportselection=False, activestyle="none")
            for l in cands:
                lb2.insert("end", l)
            lb2.pack(fill="both", expand=True, padx=8)

            def ok():
                chosen = [cands[i] for i in lb2.curselection()]
                for l in chosen:
                    self.add_label(l)
                if chosen:
                    low = {c.lower() for c in chosen}
                    self.folder_legacy = [l for l in self.folder_legacy if l.lower() not in low]
                    self._schedule_save()
                sub.destroy()
                refresh(len(self.label_catalog) - 1 if chosen else None)

            ttk.Button(sub, text="Thêm vào folder này", command=ok).pack(pady=8)

        ent.bind("<Return>", do_add)
        ttk.Button(row, text="Thêm", command=do_add).pack(side="left", padx=(4, 0))
        bar = ttk.Frame(dlg, padding=(8, 8, 8, 0))
        bar.pack(fill="x")
        ttk.Button(bar, text="Đổi tên...", command=do_rename).pack(side="left")
        ttk.Button(bar, text="Xóa", command=do_delete).pack(side="left", padx=4)
        ttk.Button(bar, text="↑", width=3, command=lambda: do_move(-1)).pack(side="left")
        ttk.Button(bar, text="↓", width=3, command=lambda: do_move(1)).pack(side="left", padx=(2, 0))
        bar2 = ttk.Frame(dlg, padding=8)
        bar2.pack(fill="x")
        ttk.Button(bar2, text="Khôi phục nhãn cũ...", command=do_restore).pack(side="left")
        ttk.Button(bar2, text="Đóng", command=dlg.destroy).pack(side="right")
        refresh()
        ent.focus_set()
        dlg.bind("<Destroy>", lambda e: self._take_focus() if e.widget is dlg else None)

    # --- Giao diện trạng thái chấm
    def on_highlight_toggle(self):
        self.apply_filter()
        self.update_verdict_ui()
        idx = self._index_of_key(self.cur_key) if self.cur_key else None
        if idx is not None:
            self.listbox.selection_set(idx)

    def update_verdict_ui(self):
        r = self._cur_review()
        hl = self.hl_var.get()
        if not self.cur_key:
            text, bg, fg, border = "—", "#e5e5e5", "#555555", CANVAS_BG
        elif r and r.get("critical") and hl:
            text, bg, fg, border = "⚠ LỖI NGHIÊM TRỌNG", "#b00000", "white", "#ff0000"
        elif r and r.get("critical"):
            text, bg, fg, border = "✘ SAI · nghiêm trọng", "#e07b00", "white", "#e07b00"
        elif r and r.get("verdict") == "ok":
            text, bg, fg, border = "✔ ĐÚNG", "#2e9e4f", "white", "#2e9e4f"
        elif r and r.get("verdict") == "ng":
            text, bg, fg, border = "✘ SAI", "#e07b00", "white", "#e07b00"
        else:
            text, bg, fg, border = "• Chưa chấm", "#e5e5e5", "#333333", CANVAS_BG
        self.verdict_lbl.configure(text=text, bg=bg, fg=fg)
        self.canvas.configure(highlightbackground=border, highlightcolor=border)
        self._sync_chips()

    def compute_stats(self):
        ok = ng = crit = 0
        reviews = self.reviews
        for k in self._uniq_keys:   # đã khử trùng sẵn khi dựng danh sách
            r = reviews.get(k)
            if not r:
                continue
            v = r.get("verdict")
            if v == "ok":
                ok += 1
            elif v == "ng":
                ng += 1
            if r.get("critical"):
                crit += 1
        total = len(self._uniq_keys)
        reviewed = ok + ng
        return dict(total=total, reviewed=reviewed, ok=ok, ng=ng, crit=crit,
                    pending=total - reviewed, missing=self._missing)

    def update_stats(self):
        s = self.compute_stats()
        rv, total = s["reviewed"], s["total"]

        def pct(a, b):
            return f"{a / b * 100:.1f}%" if b else "—"

        self.stat_vars["reviewed"].set(f"{rv}/{total} ({pct(rv, total)})")
        self.stat_vars["ok"].set(f"{s['ok']} ({pct(s['ok'], rv)})")
        self.stat_vars["ng"].set(f"{s['ng']} ({pct(s['ng'], rv)})")
        self.stat_vars["crit"].set(f"{s['crit']} ({pct(s['crit'], rv)})")
        self.stat_vars["pending"].set(str(s["pending"]))
        self.stat_vars["missing"].set(str(s["missing"]))
        self.progress.configure(maximum=max(total, 1), value=rv)
        self.acc_var.set(f"Độ chính xác (đúng/đã chấm): {pct(s['ok'], rv)}")

    # --- Lưu / xuất
    def _schedule_save(self):
        if self._save_job:
            self.after_cancel(self._save_job)
        self._save_job = self.after(SAVE_DELAY_MS, self.flush_save)

    def review_path(self):
        return os.path.join(self.root, REVIEW_FILENAME) if self.root else ""

    def json_prefix(self):
        return clean_prefix(self.json_root_var.get()) or clean_prefix(self.root)

    def flush_save(self):
        """Ghi kết quả chấm + danh mục nhãn của folder hiện tại vào <folder>/image_review.json."""
        self._save_job = None
        if self._scanning:
            # Dữ liệu của folder đang quét chưa nạp xong: tuyệt đối không ghi (tránh ghi đè mất kết quả)
            self._save_job = self.after(SAVE_DELAY_MS, self.flush_save)
            return
        path = self.review_path()
        if not path or not os.path.isdir(self.root):
            return
        root_key = root_prefix(self.root)
        root_len = len(self.root) + 1
        prefix = self.json_prefix()
        items = []
        for k, r in self.reviews.items():
            if not k.startswith(root_key):
                continue
            p = r.get("path")
            # Giữ nguyên hoa/thường của đường dẫn thật bằng cắt chuỗi (không gọi relpath/norm_key cho từng mục)
            if p and p.startswith(self.root + os.sep) and os.path.normcase(p) == k:
                rel = p[root_len:]
            else:
                rel = k[len(root_key):]
            items.append((rel.replace(os.sep, "/"),
                          {kk: v for kk, v in r.items() if kk not in ("path", "file")}))
        if (not items and not self.label_catalog and not self.folder_legacy
                and not os.path.exists(path)):
            return
        items.sort(key=lambda t: path_sort_key(t[0]))
        dumps = lambda o: json.dumps(o, ensure_ascii=False)  # noqa: E731  (encoder C, nhanh)
        head = (f'{{\n "version": {REVIEW_VERSION},\n "root": {dumps(prefix)},\n'
                f' "labels": {dumps(list(self.label_catalog))},\n'
                f' "legacy_labels": {dumps(list(self.folder_legacy))},\n')
        if items:
            body = ",\n".join(f"  {dumps(f'{prefix}/{rel}')}: {dumps(r)}" for rel, r in items)
            text = head + ' "reviews": {\n' + body + "\n }\n}\n"
        else:
            text = head + ' "reviews": {}\n}\n'
        tmp = path + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(text)
            os.replace(tmp, path)
        except OSError as e:
            self.set_status(f"⚠ Không ghi được {path} (folder chỉ đọc?): {e}")

    def on_close(self):
        self.save_note()
        if self._save_job:
            self.after_cancel(self._save_job)
            self._save_job = None
        if not self._scanning:
            self.flush_save()
        self._scan_id += 1
        self.pool.shutdown(wait=False, cancel_futures=True)
        self.destroy()

    # --- JSON trong folder ảnh
    def _set_json_root(self, value):
        self.json_root_var.set(value)
        self._json_root_applied = clean_prefix(value)

    def on_json_root_changed(self):
        if not self.root:
            return
        new = clean_prefix(self.json_root_var.get())
        if new.lower() == clean_prefix(self.root).lower():
            new = ""
        self.json_root_var.set(new)
        if new == self._json_root_applied:
            return
        self._json_root_applied = new
        self._schedule_save()
        self.set_status(f"Đã đổi gốc đường dẫn trong JSON → {new or clean_prefix(self.root)}. "
                        f"File {REVIEW_FILENAME} sẽ được ghi lại.")

    def reset_json_root(self):
        if not self.root:
            return
        self._set_json_root("")
        self._schedule_save()
        self.set_status("Đã đặt lại gốc đường dẫn trong JSON về đường dẫn thật của folder.")

    def detect_prefix(self, file_root, entries):
        if file_root:
            return clean_prefix(file_root)
        absk = [str(k).replace("\\", "/") for k in entries]
        absk = [k for k in absk if is_abs_path(k)]
        if not absk:
            return ""
        actual = clean_prefix(self.root)
        if all(k.lower().startswith(actual.lower() + "/") for k in absk):
            return actual
        try:
            return posixpath.commonpath([k.rpartition("/")[0] for k in absk])
        except ValueError:
            return ""

    def map_entries(self, entries, prefix):
        pfx = clean_prefix(prefix)
        mapped, skipped = {}, 0
        for raw, r in entries.items():
            rel = entry_rel(raw, pfx)
            if rel is None:
                skipped += 1
                continue
            cr = clean_review(r)
            if cr is None:
                continue
            path = os.path.join(self.root, *rel.split("/"))
            cr["path"] = os.path.abspath(path)
            mapped[norm_key(path)] = cr
        return mapped, skipped

    def load_folder_reviews(self):
        """Nạp <folder>/image_review.json (nếu có) và dựng danh mục nhãn CỦA folder này. Trả về số mục mới nạp."""
        self._set_json_root("")
        path = self.review_path()
        self.json_path_var.set(f"Lưu tại: {path}")
        if os.path.isfile(path):
            try:
                with open(path, "r", encoding="utf-8-sig") as f:
                    data = json.load(f)
            except (OSError, ValueError) as e:
                try:
                    shutil.copyfile(path, path + ".bad")
                except OSError:
                    pass
                self._set_folder_catalog(None)
                self.set_status(f"⚠ Không đọc được {REVIEW_FILENAME} ({e}); đã sao lưu thành .bad")
                return 0
            file_root, entries = parse_review_json(data)
            mapped, _ = self.map_entries(entries, self.detect_prefix(file_root, entries))
            added = 0
            for k, r in mapped.items():
                if k not in self.reviews:
                    self.reviews[k] = r
                    added += 1
            if file_root and clean_prefix(file_root).lower() != clean_prefix(self.root).lower():
                self._set_json_root(file_root)
            self._set_folder_catalog(data)
            return added
        prefix = root_prefix(self.root)
        moved = {k: v for k, v in self.legacy.items()
                 if k.startswith(prefix) and k not in self.reviews and isinstance(v, dict)}
        if moved:
            self.reviews.update(moved)
            self._schedule_save()
        self._set_folder_catalog(None)
        return len(moved)

    def import_json(self):
        if not self.root or not os.path.isdir(self.root) or self._scanning:
            return self.set_status("⚠ Hãy chọn folder ảnh (và chờ quét xong) trước khi import.")
        path = filedialog.askopenfilename(
            title="Chọn file JSON kết quả chấm", initialdir=self.root,
            filetypes=[("JSON", "*.json"), ("Tất cả", "*.*")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8-sig") as f:
                data = json.load(f)
        except (OSError, ValueError) as e:
            return messagebox.showerror("Lỗi", f"Không đọc được file JSON:\n{e}")
        file_root, entries = parse_review_json(data)
        if not entries:
            return messagebox.showwarning("File rỗng", "Không tìm thấy kết quả chấm nào trong file này.")
        self._import_dialog(path, file_root, entries)

    def _import_dialog(self, path, file_root, entries):
        dlg = tk.Toplevel(self)
        dlg.title("Import kết quả chấm từ JSON")
        dlg.transient(self)
        dlg.grab_set()
        frm = ttk.Frame(dlg, padding=12)
        frm.pack(fill="both", expand=True)
        frm.columnconfigure(1, weight=1)

        ttk.Label(frm, text="File:").grid(row=0, column=0, sticky="nw")
        ttk.Label(frm, text=f"{path}\n({len(entries)} mục)", wraplength=480).grid(
            row=0, column=1, sticky="w")
        ttk.Label(frm, text="Folder ảnh hiện tại:").grid(row=1, column=0, sticky="nw", pady=(6, 0))
        ttk.Label(frm, text=self.root, wraplength=480).grid(row=1, column=1, sticky="w", pady=(6, 0))
        ttk.Label(frm, text="Đường dẫn gốc\ntrong file JSON:").grid(
            row=2, column=0, sticky="nw", pady=(6, 0))
        prefix_var = tk.StringVar(value=self.detect_prefix(file_root, entries))
        ent = ttk.Entry(frm, textvariable=prefix_var, width=60)
        ent.grid(row=2, column=1, sticky="ew", pady=(6, 0))
        ttk.Label(frm, foreground="#777", wraplength=480,
                  text="Phần đường dẫn này trong file sẽ được thay bằng folder ảnh hiện tại. "
                       "Sửa lại nếu file được tạo trên máy/ổ đĩa khác."
                  ).grid(row=3, column=1, sticky="w")

        info = tk.StringVar()
        lbl = tk.Label(frm, textvariable=info, anchor="w", justify="left", wraplength=480)
        lbl.grid(row=4, column=0, columnspan=2, sticky="w", pady=(8, 4))
        present_rel = {f.lower() for f in self.files}

        def update_preview(*_):
            pfx = clean_prefix(prefix_var.get())
            matched = skipped = 0
            for raw in entries:
                rel = entry_rel(raw, pfx)
                if rel is None:
                    skipped += 1
                elif rel.lower() in present_rel:
                    matched += 1
            lbl.configure(fg="#1a7f37" if matched else "#b00000")
            info.set(f"Khớp với ảnh đang liệt kê: {matched}/{len(entries)}\n"
                     f"Bị bỏ qua (không nằm dưới đường dẫn gốc): {skipped}")

        prefix_var.trace_add("write", update_preview)
        update_preview()

        policy = tk.StringVar(value="overwrite")
        ttk.Radiobutton(frm, text="Ghi đè kết quả hiện có của các ảnh trùng",
                        value="overwrite", variable=policy).grid(
            row=5, column=0, columnspan=2, sticky="w")
        ttk.Radiobutton(frm, text="Giữ kết quả hiện có, chỉ thêm cho ảnh chưa chấm",
                        value="keep", variable=policy).grid(
            row=6, column=0, columnspan=2, sticky="w")

        btns = ttk.Frame(frm)
        btns.grid(row=7, column=0, columnspan=2, sticky="e", pady=(10, 0))

        def do_import():
            mapped, skipped = self.map_entries(entries, prefix_var.get())
            if not mapped:
                return messagebox.showwarning(
                    "Không có mục hợp lệ", "Không mục nào khớp đường dẫn gốc đã nhập.", parent=dlg)
            dlg.destroy()
            self._apply_import(mapped, skipped, policy.get())

        ttk.Button(btns, text="Hủy", command=dlg.destroy).pack(side="right")
        ttk.Button(btns, text="Import", command=do_import).pack(side="right", padx=(0, 6))
        ent.focus_set()

    def _apply_import(self, mapped, skipped, policy):
        if self._save_job:
            self.after_cancel(self._save_job)
            self.flush_save()
        rp = self.review_path()
        if rp and os.path.isfile(rp):
            try:
                shutil.copyfile(rp, rp + ".bak")
            except OSError:
                pass
        self._absorb_labels(mapped)
        added = updated = kept = 0
        for k, r in mapped.items():
            old = self.reviews.get(k)
            if old is None:
                self.reviews[k] = r
                added += 1
            elif policy == "overwrite" or not old.get("verdict"):
                self.reviews[k] = r
                updated += 1
            else:
                kept += 1
        self.undo_stack.clear()
        self._schedule_save()
        self.apply_filter()
        self.update_stats()
        self._sync_note()
        self.update_verdict_ui()
        self._take_focus()
        self.set_status(f"Import xong: thêm {added}, ghi đè {updated}, giữ nguyên {kept}, "
                        f"bỏ qua {skipped}. (Bản sao lưu: {REVIEW_FILENAME}.bak)")

    def export_csv(self):
        self.save_note()
        if not self.all_names:
            return self.set_status("Chưa có ảnh nào để xuất.")
        path = filedialog.asksaveasfilename(
            title="Xuất kết quả chấm", defaultextension=".csv",
            initialfile="review_results.csv", filetypes=[("CSV", "*.csv")])
        if not path:
            return
        rows = []
        for n in self.all_names:
            f, k = self.found.get(n), self.keys.get(n)
            r = self.reviews.get(k) if k else None
            if not f:
                status = "missing"
            elif not r or not r.get("verdict"):
                status = "unreviewed"
            else:
                status = "correct" if r["verdict"] == "ok" else "wrong"
            rows.append([n, f or "", f.rpartition("/")[0] if f else "",
                         os.path.join(self.root, *f.split("/")) if f else "",
                         status, int(bool(r and r.get("critical"))),
                         ";".join((r or {}).get("labels") or []),
                         (r or {}).get("note", ""), (r or {}).get("ts", "")])
        try:
            with open(path, "w", encoding="utf-8-sig", newline="") as fh:
                w = csv.writer(fh)
                w.writerow(["name", "file", "folder", "path", "status", "critical", "labels", "note", "time"])
                w.writerows(rows)
        except OSError as e:
            return messagebox.showerror("Lỗi", f"Không ghi được file: {e}")
        self.set_status(f"Đã xuất {len(rows)} dòng → {path}")

    def clear_reviews(self):
        targets = [k for k in self._uniq_keys if k in self.reviews]
        if not targets:
            return self.set_status("Các ảnh đang làm việc chưa có đánh giá nào.")
        if not messagebox.askyesno(
                "Xóa toàn bộ đánh giá",
                f"Xóa {len(targets)} đánh giá của các ảnh đang liệt kê? Không hoàn tác được."):
            return
        for k in targets:
            self.reviews.pop(k, None)
        self.undo_stack.clear()
        self._schedule_save()
        self.apply_filter()
        self.update_stats()
        self._sync_note()
        self.update_verdict_ui()
        self.set_status(f"Đã xóa {len(targets)} đánh giá.")

    # ------------------------------------------------------------ Hiển thị ảnh
    def set_status(self, msg):
        self.status_var.set(msg)

    def show_from_entry(self):
        self.on_folder_changed()
        if self._scanning:
            return self.set_status("⏳ Đang quét folder, hãy thử lại sau giây lát.")
        name = self.name_var.get().strip()
        if not name:
            return self.set_status("Nhập tên ảnh để mở nhanh, hoặc chọn ảnh trong danh sách bên trái.")
        self.show_image(name)
        idx = self._index_of_key(self.cur_key) if self.cur_key else None
        if idx is not None:
            self.listbox.selection_clear(0, "end")
            self.listbox.selection_set(idx)
            self.listbox.see(idx)
        self._take_focus()

    def _resolve_one(self, name):
        rel = resolve_many([name], self.files)[name]
        if not rel and os.path.isdir(self.root):
            self.files, _ = scan_images(self.root, self.recursive_var.get())
            rel = resolve_many([name], self.files)[name]
        return rel

    def _fail_image(self, msg):
        self.clear_image()
        self.cur_file = self.cur_key = self.cur_path = None
        self._sync_note()
        self.update_verdict_ui()
        self.set_status(msg)

    def show_image(self, name):
        self.save_note()
        name = name.strip()
        if not self.root or not os.path.isdir(self.root):
            return self.set_status("⚠ Folder không tồn tại, hãy kiểm tra lại đường dẫn.")
        if not name:
            return self.set_status("⚠ Hãy nhập tên ảnh / product.")

        rel = self.found.get(name) if name in self.found else self._resolve_one(name)
        if not rel:
            self._load_tok += 1
            return self._fail_image(f"⚠ Không tìm thấy ảnh '{name}' trong folder.")
        path = os.path.join(self.root, *rel.split("/"))

        # Cập nhật ngay trạng thái chấm; phần giải mã ảnh chạy nền nên phím tắt luôn phản hồi tức thì
        self.cur_file = rel
        self.cur_path = os.path.abspath(path)
        self.cur_key = norm_key(path)
        self._sync_note()
        self.update_verdict_ui()
        self._load_tok += 1
        self._request_image(path, self._load_tok)

    # --- Nạp ảnh nền + cache + nạp trước
    def _decode_job(self, path):
        img = self.cache.get(path)
        if img is None:
            img = decode_image(path)
            self.cache.put(path, img)
        return img

    def _submit(self, path):
        fut = self._pending.get(path)
        if fut is not None and not fut.cancelled():
            return fut
        fut = self.pool.submit(self._decode_job, path)
        self._pending[path] = fut
        fut.add_done_callback(lambda f, p=path: self._pending.pop(p, None)
                              if self._pending.get(p) is f else None)
        return fut

    def _request_image(self, path, tok):
        img = self.cache.get(path)
        if img is not None:
            return self._display(img, path)
        self.clear_image()  # tránh hiển thị ảnh cũ trong khi đang chấm ảnh mới
        self.canvas.create_text(20, 20, anchor="nw", fill="#aaaaaa",
                                text="⏳ Đang tải ảnh...", tags="loading")
        self.set_status(f"⏳ Đang tải {path} ...")
        for p, f in list(self._pending.items()):  # bỏ các tác vụ chưa chạy của ảnh đã lướt qua
            if p != path:
                f.cancel()
        self._poll_load(self._submit(path), path, tok)

    def _poll_load(self, fut, path, tok):
        if tok != self._load_tok:
            return
        if not fut.done():
            self.after(12, lambda: self._poll_load(fut, path, tok))
            return
        try:
            img = fut.result()
        except CancelledError:
            return self._poll_load(self._submit(path), path, tok)
        except Exception as e:
            return self._fail_image(f"⚠ Không mở được ảnh: {e}")
        self._display(img, path)

    def _display(self, img, path):
        self.orig = img
        self.fit_mode, self.fit_up = True, False
        self.cx, self.cy = img.size[0] / 2, img.size[1] / 2
        self.render()
        self.set_status(f"🖼 {path}  ({img.size[0]}x{img.size[1]})")
        self.after_idle(self._prefetch)

    def _prefetch(self):
        i = self._cur_index()
        if i is None or self.orig is None:
            return
        step = self._last_step or 1
        for off in (step, -step, 2 * step):
            j = i + off
            if 0 <= j < len(self.visible_names):
                rel = self.found.get(self.visible_names[j])
                if rel:
                    p = os.path.join(self.root, *rel.split("/"))
                    if not self.cache.has(p) and p not in self._pending:
                        self._submit(p)

    def clear_image(self):
        self.orig = None
        self._photo = None
        if self._render_job:
            self.after_cancel(self._render_job)
            self._render_job = None
        self.canvas.delete("all")
        self.hbar.set(0, 1)
        self.vbar.set(0, 1)
        self.zoom_var.set("—")

    # ------------------------------------------------------------ Zoom / khung nhìn
    def _view_size(self):
        return (max(self.canvas.winfo_width() - 2 * CANVAS_HL, 1),
                max(self.canvas.winfo_height() - 2 * CANVAS_HL, 1))

    def _fit_scale(self):
        cw, ch = self._view_size()
        cw, ch = max(cw, 50), max(ch, 50)
        ow, oh = self.orig.size
        s = min(cw / ow, ch / oh)
        if not self.fit_up:
            s = min(s, 1.0)
        return max(MIN_SCALE, min(MAX_SCALE, s))

    def _schedule_render(self):
        """Gộp nhiều sự kiện (lăn chuột, kéo, đổi cỡ cửa sổ) thành 1 lần vẽ khi rảnh."""
        if self._render_job is None and self.orig is not None:
            self._render_job = self.after_idle(self.render)

    def set_scale(self, new_scale):
        if self.orig is None:
            return
        self.fit_mode = False
        self.scale = max(MIN_SCALE, min(MAX_SCALE, new_scale))
        self.zoom_var.set(f"{self.scale * 100:.0f}%")
        self._schedule_render()

    def _base_scale(self):
        if self.orig is not None and self.fit_mode:
            self.scale = self._fit_scale()
        return self.scale

    def zoom_in(self):
        if self.orig is not None:
            self.set_scale(self._base_scale() * ZOOM_STEP)

    def zoom_out(self):
        if self.orig is not None:
            self.set_scale(self._base_scale() / ZOOM_STEP)

    def zoom_actual(self):
        self.set_scale(1.0)

    def zoom_fit(self):
        if self.orig is None:
            return
        self.fit_mode, self.fit_up = True, True
        self._schedule_render()

    def on_wheel(self, event):
        if event.delta > 0:
            self.zoom_in()
        elif event.delta < 0:
            self.zoom_out()

    def on_canvas_resize(self, _event):
        self._schedule_render()

    def _on_press(self, e):
        self.canvas.focus_set()
        self._drag = (e.x, e.y, self._off[0], self._off[1])

    def _on_drag(self, e):
        if self.orig is None or not self._drag:
            return
        x0, y0, ox, oy = self._drag
        cw, ch = self._view_size()
        s = self.scale
        self.cx = (ox - (e.x - x0) + cw / 2) / s
        self.cy = (oy - (e.y - y0) + ch / 2) / s
        self._schedule_render()

    def _on_scroll(self, axis, *args):
        if self.orig is None:
            return
        cw, ch = self._view_size()
        view = (cw, ch)[axis]
        s = self.scale
        total = self.orig.size[axis] * s
        off = self._off[axis]
        if args[0] == "moveto":
            off = float(args[1]) * total
        elif args[0] == "scroll":
            n = int(args[1])
            off += n * (40 if args[2] == "units" else view * 0.9)
        c = (off + view / 2) / s
        if axis == 0:
            self.cx = c
        else:
            self.cy = c
        self._schedule_render()

    def render(self):
        """Chỉ cắt + resize PHẦN ẢNH ĐANG NHÌN thấy -> chi phí tỉ lệ với kích thước khung, không với kích thước ảnh."""
        self._render_job = None
        if self.orig is None:
            return
        ow, oh = self.orig.size
        cw, ch = self._view_size()
        if self.fit_mode:
            self.scale = self._fit_scale()
        s = self.scale
        w, h = ow * s, oh * s

        def axis_off(c, view, total):
            if total <= view:
                return (total - view) / 2          # ảnh nhỏ hơn khung: canh giữa
            return max(0.0, min(total - view, c * s - view / 2))

        ox, oy = axis_off(self.cx, cw, w), axis_off(self.cy, ch, h)
        self.cx, self.cy = (ox + cw / 2) / s, (oy + ch / 2) / s
        self._off = (ox, oy)

        x0 = min(max(0, int(ox / s)), ow - 1)
        y0 = min(max(0, int(oy / s)), oh - 1)
        x1 = max(x0 + 1, min(ow, int(math.ceil(min(w, ox + cw) / s))))
        y1 = max(y0 + 1, min(oh, int(math.ceil(min(h, oy + ch) / s))))
        tile = self.orig if (x0, y0, x1, y1) == (0, 0, ow, oh) else self.orig.crop((x0, y0, x1, y1))
        dw, dh = max(1, round((x1 - x0) * s)), max(1, round((y1 - y0) * s))
        if (dw, dh) != tile.size:
            if s < 1:
                tile = tile.resize((dw, dh), Image.LANCZOS, reducing_gap=2.0)
            else:
                tile = tile.resize((dw, dh), Image.BILINEAR)
        self._photo = ImageTk.PhotoImage(tile)

        self.canvas.delete("all")
        self.canvas.configure(scrollregion=(0, 0, cw, ch))
        self.canvas.create_image(round(x0 * s - ox), round(y0 * s - oy),
                                 image=self._photo, anchor="nw")
        self.hbar.set(*((0, 1) if w <= cw else (ox / w, (ox + cw) / w)))
        self.vbar.set(*((0, 1) if h <= ch else (oy / h, (oy + ch) / h)))
        self.zoom_var.set(f"{s * 100:.0f}%")


if __name__ == "__main__":
    ImageViewerApp().mainloop()