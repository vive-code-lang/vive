"""Create a document over loopback, then reopen the same store and read it."""
import http.client
import json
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
                                    '0'], stdout=subprocess.PIPE, text=True)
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
                assert request(port, 'PATCH', missing, b'{"age":1}')[0] == 404
                status, _, syntax = request(port, 'POST', collection, b'{"age":')
                assert status == 400 and b'cannot parse object value' in syntax
                fields = {'query': '{Users{z:name a:age z:name a:age}}'}
                status, _, body = request(port, 'POST', '/api/v1/graphql', json.dumps(fields))
                assert status == 200 and body == b'{"data":{"Users":[{"a":-25,"z":"John"}]}}\n'
                query = 'query Lookup{Users(docID:' + json.dumps(doc) + '){z:name z:age z:_docID}}'
                status, _, body = request(port, 'POST', '/api/v1/graphql', json.dumps({'query': query}))
                errors = json.loads(body)['errors']
                pairs = ['name and age', 'name and _docID', 'age and _docID']
                assert status == 200 and len(errors) == len(pairs)
                assert all(pair + ' are different fields' in err['message'] for pair, err in zip(pairs, errors))
            got = request(port, 'GET', collection+'/document/'+doc)
            assert got == (200, 'application/json', ('{"_docID":"'+doc+'","age":-25,"name":"John"}\n').encode())
            if not first:
                path = collection + '/document/' + doc
                assert request(port, 'DELETE', path) == (200, None, b'')
                status, _, body = request(port, 'PATCH', path, b'{"age":1}')
                assert status == 400 and json.loads(body) == {
                    'error': 'a document with the given ID has been deleted. DocID: ' + doc
                }
            print(got[2].decode().strip())
        finally:
            service.terminate()
            assert service.wait(timeout=5) == 0
