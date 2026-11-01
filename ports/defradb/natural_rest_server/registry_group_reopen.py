"""Read a published group through the directory service and reject a second physical owner."""
import http.client
import json
from contextlib import contextmanager
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

product = Path(sys.argv[1]).resolve()

@contextmanager
def server(path):
    proc = subprocess.Popen([product / "natural-rest-server", "--directory", path,
                             product / "client/typed-client", "0"], stdout=subprocess.PIPE)
    try:
        yield proc, proc.stdout.readline().decode().strip()
    finally:
        proc.terminate()
        proc.wait(timeout=5)

def request(address, method, target, body=None):
    host = urlsplit(address)
    conn = http.client.HTTPConnection(host.hostname, host.port, timeout=5)
    conn.request(method, target, body, {"Content-Type": "application/json"})
    response = conn.getresponse()
    value = response.read()
    conn.close()
    return response.status, json.loads(value) if value else None

with tempfile.TemporaryDirectory() as temporary:
    root = Path(temporary)
    users = b"type Users { name: String age: Int }"
    flags = b"type Flags { flag: Boolean }"
    with server(root) as (_, address):
        for sdl in (users, flags):
            assert request(address, "POST", "/api/v1/collections", sdl)[0] == 200
        expected = request(address, "GET", "/api/v1/collections")
    group = root / "@Users"
    group.mkdir()
    for name in ("Users", "Flags"):
        (root / name).rename(group / name)
    with server(root) as (_, address):
        assert request(address, "GET", "/api/v1/collections") == expected
        assert request(address, "POST", "/api/v1/collections", flags)[0] == 409
        status, ids = request(address, "POST", "/api/v1/collections/Flags", b'{"flag":true}')
        assert status == 200
    with server(root) as (_, address):
        status, document = request(address, "GET", "/api/v1/collections/Flags/document/" + ids[0])
        assert status == 200 and document["flag"] is True
    shutil.copytree(group / "Users", root / "Users")
    with server(root) as (proc, address):
        assert not address and proc.wait(timeout=5) == 1
