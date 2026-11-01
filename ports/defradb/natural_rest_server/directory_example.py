"""Register scalar collections with the Go client and reopen without an SDL argument."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

build, cli = (Path(arg).resolve() for arg in sys.argv[1:])
users = 'type Users { name: String age: Int }'
people = 'type People { nick: String }'
flags = 'type Flags { flag: Boolean }'

@contextmanager
def server(directory):
    proc = subprocess.Popen([build / 'natural-rest-server', '--directory', directory,
                             build / 'client/typed-client', '0'], stdout=subprocess.PIPE, text=True)
    try:
        address = urlsplit(proc.stdout.readline().strip()).netloc
        assert address
        yield address
    finally:
        proc.terminate()
        assert proc.wait(timeout=5) == 0

def request(address, config, *args, status=0):
    result = subprocess.run([cli, '--rootdir', config, '--url', address, 'client', *args],
                            capture_output=True, text=True, timeout=10)
    assert result.returncode == status, result.stderr
    return json.loads(result.stdout) if result.stdout else None

with tempfile.TemporaryDirectory() as temporary:
    root = Path(temporary)
    directory = root / 'database'
    directory.mkdir()
    config = root / 'client'
    with server(directory) as address:
        assert request(address, config, 'collection', 'describe') == []
        request(address, config, 'collection', 'add', flags)
        request(address, config, 'collection', 'add', users + ' ' + flags, status=1)
        catalog = request(address, config, 'collection', 'describe')
        assert [collection['Name'] for collection in catalog] == ['Flags']
        added = request(address, config, 'collection', 'add', users + ' ' + people)
        assert [collection['Name'] for collection in added] == ['Users', 'People']
        john, = request(address, config, 'document', 'add', '--collection-name', 'Users',
                        '{"name":"John","age":27}')
        ada, = request(address, config, 'document', 'add', '--collection-name', 'People',
                       '{"nick":"Ada"}')
        lookup = 'query Lookup{row:Users(docID:' + json.dumps(john) + '){id:_docID name age}}'
        assert request(address, config, 'query', lookup) == {
            'data': {'row': [{'id': john, 'name': 'John', 'age': 27}]}}
    with server(directory) as address:
        catalog = request(address, config, 'collection', 'describe')
        assert {collection['Name'] for collection in catalog} == {'People', 'Flags', 'Users'}
        stored, = request(address, config, 'collection', 'describe', '--collection-name', 'Users')
        for option, field in (('--collection-id', 'CollectionID'), ('--version-id', 'VersionID')):
            assert request(address, config, 'collection', 'describe', option, stored[field]) == [stored]
        assert request(address, config, 'collection', 'describe', '--collection-id', 'missing') == []
        request(address, config, 'collection', 'describe', '--version-id', 'missing', status=1)
        request(address, config, 'collection', 'add', users, status=1)
        assert request(address, config, 'document', 'get', '--collection-name', 'Users', john)['age'] == 27
        assert request(address, config, 'document', 'get', '--collection-name', 'People', ada)['nick'] == 'Ada'
        assert request(address, config, 'query', '{People{nick}}') == {'data': {'People': [{'nick': 'Ada'}]}}
        request(address, config, 'document', 'add', '--collection-name', 'People', '{"nick":"Jo"}')
        rows = request(address, config, 'query', '{People{nick}}')['data']['People']
        page = request(address, config, 'query', '{People(offset:1,limit:1){nick}}')
        assert len(rows) == 2 and page['data']['People'] == rows[1:]
        request(address, config, 'document', 'get', '--collection-name', 'Users', ada, status=1)
        flag, = request(address, config, 'document', 'add', '--collection-name', 'Flags',
                        '{"flag":false}')
    with server(directory) as address:
        assert request(address, config, 'document', 'get', '--collection-name', 'Flags', flag)['flag'] is False
        request(address, config, 'document', 'update', '--collection-name', 'Flags',
                '--docID', flag, '--updater', '{"flag":true}')
        assert request(address, config, 'document', 'get', '--collection-name', 'Flags', flag)['flag'] is True
        print('Reopened Users, People and Flags and updated the Boolean field.')
