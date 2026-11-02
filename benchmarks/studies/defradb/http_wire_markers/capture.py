import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys

project, client, output = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
records = []
with socket.socket() as server:
    server.bind(("127.0.0.1", 0))
    server.listen()
    server.settimeout(10)
    endpoint = "http://127.0.0.1:%d" % server.getsockname()[1]
    command = [str(client), endpoint]
    env = {**os.environ, "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}
    proc = subprocess.Popen(command, cwd=project, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        for collection in ("Users", "LedgerEntries", "ArchivedDocuments"):
            for i in range(8):
                for method in ("PATCH", "DELETE"):
                    with server.accept()[0] as conn:
                        conn.settimeout(5)
                        data = b""
                        while b"\r\n\r\n" not in data:
                            packet = conn.recv(16384)
                            assert packet
                            data += packet
                        head, body = data.split(b"\r\n\r\n", 1)
                        line, *fields = head.split(b"\r\n")
                        headers = dict((k.lower(),v.strip()) for k, v in (f.split(b":",1) for f in fields))
                        length = int(headers.get(b"content-length", b"0"))
                        while len(body) < length:
                            chunk = conn.recv(length - len(body))
                            assert chunk
                            body += chunk
                        doc = "bae-c94acbfa-dd53-40d0-97f3-%012x" % i
                        assert line.decode() == f"{method} /api/v0/collections/{collection}/document/{doc} HTTP/1.1"
                        assert len(body) == length
                        if method == "PATCH":
                            assert json.loads(body) == [{"op":"replace","path":"/name","value":f"row-{i}"}]
                        else:
                            assert not body
                        raw = head + b"\r\n\r\n" + body
                        index = len(records)
                        (output / f"wire-{index:02d}.bin").write_bytes(raw)
                        records.append(dict(index=index,collection=collection,id=doc,method=method,
                                            id_at=raw.index(doc.encode()),body_at=len(head)+4,
                                            body_len=length,wire_len=len(raw)))
                        conn.sendall(b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
        stdout, stderr = proc.communicate(timeout=10)
        assert proc.returncode == 0,(stdout,stderr)
    finally:
        if proc.poll() is None:
            proc.terminate()
            print(proc.communicate(timeout=5),file=sys.stderr)
source=subprocess.check_output(["git","rev-parse","HEAD"],cwd=project,text=True).strip()
(output / "capture.json").write_text(json.dumps(dict(source=source,argv=command,pid=proc.pid,
    listener_pid=os.getpid(),cwd=str(project),exit=proc.returncode,records=records),indent=2)+"\n")
print(source, len(records), sum(r["wire_len"] for r in records))

