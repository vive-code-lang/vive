"""Create a document over loopback, then reopen the same store and read it."""
import http.client
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

build = Path(sys.argv[1]).resolve()
collection = '/api/v0/collections/Users'
doc = 'bae-03f1335f-0558-5c3d-8f5f-c688330cccc9'

def request(port, method, path, body=None):
    connection = http.client.HTTPConnection('127.0.0.1', port, timeout=5)
    try:
        connection.request(method, path, body, {'Content-Type': 'application/json'} if body is not None else {})
        response = connection.getresponse()
        return response.status, response.getheader('Content-Type'), response.read()
    finally:
        connection.close()

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    schema = root / 'users.graphql'
    schema.write_text('type Users { name: String age: Int }')
    for first in (True, False):
        service = subprocess.Popen([build / 'natural-rest-server', schema, root / 'users.store',
                                    build / 'client/typed-client', '0'], stdout=subprocess.PIPE, text=True)
        try:
            port = urlsplit(service.stdout.readline().strip()).port
            assert port is not None
            if first:
                made = request(port, 'POST', collection, b'{"name":"John","age":27}')
                assert made == (200, 'application/json', ('["'+doc+'"]\n').encode())
                assert request(port, 'PATCH', collection+'/document/'+doc, b'{"age":-25}') == (200, None, b'')
                invalid = b'{"age":false,"age":4}'
                error = b'{"error":"value doesn\'t contain number; it contains false"}\n'
                assert request(port, 'PATCH', collection+'/document/'+doc, invalid) == (400, 'application/json', error)
                missing = collection+'/document/'+doc[:-1]+'0'
                assert request(port, 'PATCH', missing, invalid)[0] == 404
                status, _, syntax = request(port, 'POST', collection, b'{"age":')
                assert status == 400 and b'cannot parse object value' in syntax
            got = request(port, 'GET', collection+'/document/'+doc)
            assert got == (200, 'application/json', ('{"_docID":"'+doc+'","age":-25,"name":"John"}\n').encode())
            print(got[2].decode().strip())
        finally:
            service.terminate()
            assert service.wait(timeout=5) == 0
