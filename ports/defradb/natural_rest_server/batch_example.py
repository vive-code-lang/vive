"""Create two documents in one request and reopen the canonical collection."""
from contextlib import contextmanager
import http.client
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

product = Path(sys.argv[1]).resolve()
route = '/api/v1/collections/Users'
john = {'name': 'John', 'age': 27}
jane = {'age': 19, 'name': 'Jane'}

@contextmanager
def serve(directory):
    p = subprocess.Popen([product / 'natural-rest-server', '--directory', directory,
                          product / 'client/typed-client', '0'], stdout=subprocess.PIPE, text=True)
    try:
        yield urlsplit(p.stdout.readline()).port
    finally:
        p.terminate()
        assert p.wait(timeout=10) == 0

def request(port, method, path, body=None, status=200):
    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=10)
    try:
        conn.request(method, path, body, {'Content-Type': 'application/json'})
        response = conn.getresponse()
        result = response.read()
        assert response.status == status, result
        return json.loads(result)
    finally:
        conn.close()

with tempfile.TemporaryDirectory() as temporary:
    directory = Path(temporary)
    with serve(directory) as port:
        request(port, 'POST', '/api/v1/collections', 'type Users { name: String age: Int }')
        store = directory / 'Users' / 'documents.store'
        before = store.read_bytes()
        request(port, 'POST', route, json.dumps([john, john]), status=409)
        assert store.read_bytes() == before
        ids = request(port, 'POST', route, json.dumps([john, jane]))
    with serve(directory) as port:
        for doc, fields in zip(ids, (john, jane), strict=True):
            assert request(port, 'GET', route + '/document/' + doc) == fields | {'_docID': doc}
        print(*ids, sep='\n')
