"""Run an unlimited null-equality query against the typed-client executable."""
from io import BytesIO
from pathlib import Path
import subprocess
import sys

exe = Path(sys.argv[1]).resolve()
requests = bytes.fromhex(
    "03 01 01 01 "                  # Insert an empty document at handle 1 first.
    "06 01 01 00 03 01 00 "        # Insert null in slot 3 at handle 0.
    "09 01 05 00 03 00 01 03 03 00"  # Project slot 3 where slot 3 equals null.
)
output = BytesIO(subprocess.run([exe], input=requests, capture_output=True, check=True).stdout)
def reply():
    length = output.read(1)
    if not length:
        raise ValueError("missing reply")
    body = output.read(length[0])
    if len(body) != length[0] or body[:2] != bytes(2):
        raise ValueError(f"unsuccessful reply {body.hex()}")
    return BytesIO(body[2:])
for _ in range(2):
    if reply().read():
        raise ValueError("unexpected mutation payload")
rows = reply()
count, = rows.read(1)
for _ in range(count):
    handle, width = rows.read(2)
    frame = rows.read(width)
    if len(frame) != width:
        raise ValueError("short field frame")
    print(f"{handle} {frame.hex() if frame else 'missing'}")
if rows.read() or output.read():
    raise ValueError("unexpected trailing reply bytes")
