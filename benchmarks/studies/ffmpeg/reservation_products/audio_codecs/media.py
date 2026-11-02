"""Fetch original measurement inputs and check complete media observations."""
import hashlib
from pathlib import Path
import shutil
import urllib.request


def checked(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"original media or complete output differs: {path.name}")


def original(inputs, name, destination, record):
    destination.parent.mkdir(parents=True, exist_ok=True)
    if name in inputs:
        shutil.copy2(inputs[name], destination)
    elif not destination.is_file():
        urllib.request.urlretrieve(record["url"], destination)
    if record.get("sha256"):
        checked(destination, record["sha256"])
    return destination
