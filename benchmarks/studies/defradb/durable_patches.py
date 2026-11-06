"""Compare acknowledged REST updates and crash recovery on the same filesystem."""
from contextlib import contextmanager
import http.client
import json
import os
from pathlib import Path
import random
import signal
import socket
import subprocess
import tempfile
import time


SCHEMA = 'type Users { name: String age: Int }'
COLLECTION = '/api/v0/collections/Users'


def request(port, method, path, body=None):
    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=15)
    try:
        conn.request(method, path, body, {'Content-Type': 'application/json'} if body else {})
        reply = conn.getresponse()
        data = reply.read()
        if not 200 <= reply.status < 300:
            raise RuntimeError(f'{method} {path}: HTTP {reply.status} {data!r}')
        return json.loads(data) if data.strip() else None
    finally:
        conn.close()


@contextmanager
def node(arm, binary, root):
    with socket.socket() as reserved:
        reserved.bind(('127.0.0.1', 0))
        port = reserved.getsockname()[1]
    if arm == 'vive':
        args = [binary/'natural-rest-server', '--directory', root, binary/'client/typed-client', str(port)]
    else:
        args = [binary, 'start', '--rootdir', root, '--url', f'127.0.0.1:{port}',
                '--no-p2p', '--no-keyring']
        if arm == 'rust':
            args += ['--durability', 'immediate']
    with tempfile.TemporaryFile() as log:
        proc = subprocess.Popen(args, stdout=log, stderr=log, start_new_session=True)
        try:
            deadline = time.monotonic() + 60
            while proc.poll() is None:
                try:
                    with socket.create_connection(('127.0.0.1', port), timeout=.1):
                        break
                except OSError:
                    if time.monotonic() >= deadline:
                        raise TimeoutError(f'{arm} startup')
                    time.sleep(.025)
            if proc.poll() is not None:
                log.seek(0)
                raise RuntimeError(f'{arm} startup: {log.read().decode(errors="replace")[-2000:]}')
            yield port
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()


def trial(arm, binary, root, payloads):
    with node(arm, binary, root) as port:
        schema_path = '/api/v1/collections' if arm == 'vive' else '/api/v0/collections'
        request(port, 'POST', schema_path, SCHEMA)
        [doc] = request(port, 'POST', COLLECTION, b'{"name":"John","age":27}')
        route = COLLECTION + '/document/' + doc
        before = request(port, 'GET', route)
        if before != {'_docID': doc, 'name': 'John', 'age': 27}:
            raise ValueError((arm, before))
        times = []
        for body in payloads:
            start = time.monotonic_ns()
            request(port, 'PATCH', route, body)
            times.append(time.monotonic_ns() - start)
    with node(arm, binary, root) as port:
        reopened = request(port, 'GET', route)
        if reopened != before | json.loads(payloads[-1]):
            raise ValueError((arm, reopened))
    return {'id': doc, 'patch_ns': times}


def build_sync_go(source, out):
    # The pinned CLI exposes Badger's default asynchronous writes. Set the
    # upstream option through a Go source overlay, leaving the checkout alone.
    original = source.resolve() / 'node/store_badger.go'
    configured = out.resolve() / 'store_badger_sync.go'
    code = original.read_text()
    default = 'badgerds.DefaultOptions(path)'
    if code.count(default) != 1:
        raise ValueError(f'cannot configure Badger sync writes at {original}')
    configured.write_text(code.replace(default, default + '.WithSyncWrites(true)'))
    overlay = out.resolve() / 'go-overlay.json'
    overlay.write_text(json.dumps({'Replace': {str(original): str(configured)}}))
    binary = out.resolve() / 'defradb-go-sync'
    subprocess.run([os.environ.get('GO', 'go'), 'build', '-mod=readonly', '-trimpath',
                    '-overlay', overlay, '-o', binary, './cmd/defradb'], cwd=source, check=True)
    return binary


def journal_trials(out, client, samples, calls):
    from ports.defradb.bootstrap_typed_client import natural_wire as wire
    from ports.defradb.bootstrap_typed_client.natural_wire import bind_schema, create, frame, integer, patch
    schema = 'bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq'
    bind = bind_schema(schema, (3, 'name'), (1, 'age'))
    seed = frame(bind) + frame(create((0, b'\x03John'), (1, integer(27))))
    ack = frame(b'\0\0')
    histories = json.loads(Path(wire.__file__).with_name('natural-history.json').read_text())
    case = next(c for c in histories['cases'] if c['stages'][0]['values'] == {'name': 'John', 'age': 27})
    doc = case['document'].encode()
    created = frame(b'\0\0' + doc + case['stages'][0]['go']['head'].encode())
    result = []
    for rep in range(samples):
        cases = [(count, grouped) for count in (calls, 4*calls) for grouped in (True, False)]
        random.Random(rep).shuffle(cases)
        for count, grouped in cases:
            values = (-25, 29)
            patches = b''.join(frame(patch(doc, (1, integer(values[i%2])))) for i in range(count))
            get = frame(bytes([1, 19, 1]) + doc)
            expected = ack + created + ack * count + frame(b'\0\0' + integer(values[(count-1)%2]))
            with tempfile.TemporaryDirectory(dir=out) as db:
                cmd = [client, '--journal', Path(db)/'rows']
                if grouped:
                    cmd.append('--group-commit')
                start = time.monotonic_ns()
                reply = subprocess.check_output(cmd, input=seed + patches + get)
                wall = time.monotonic_ns() - start
                if reply != expected:
                    raise ValueError('journal replies or final read differ')
                result.append({'repeat': rep, 'patches': count, 'grouped': grouped, 'wall_ns': wall})
    return result


def compare(out, vive, go, rust, samples, calls):
    executables = {'vive': vive.resolve(), 'go': go.resolve(), 'rust': rust.resolve()}
    payloads = [b'{"age":-25}' if i % 2 == 0 else b'{"age":29}' for i in range(calls)]
    runs = []
    for rep in range(samples):
        order = list(executables)
        random.Random(rep).shuffle(order)
        for arm in order:
            with tempfile.TemporaryDirectory(dir=out) as db:
                runs.append({'repeat': rep, 'arm': arm, **trial(arm, executables[arm], Path(db), payloads)})
    if len({r['id'] for r in runs}) != 1:
        raise ValueError('the servers generated different document identities')
    return {'scope': 'One loopback HTTP connection per acknowledged PATCH. Each trial reopens after SIGKILL.',
            'runs': runs, 'journal': journal_trials(out, vive/'client/typed-client', samples, calls)}
