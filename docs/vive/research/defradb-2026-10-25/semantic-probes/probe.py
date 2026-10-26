import json
import pathlib
import os
import socket
import subprocess
import time
import urllib.error
import urllib.request

root = pathlib.Path(__file__).parent
binary = pathlib.Path(os.environ.get("DEFRA_PROBE_BINARY", str(root / "defra")))
records = []
log = (root / 'probe-node-valid.log').open('w')
command = [str(binary), 'start', '--rootdir', str(root / 'node-valid'), '--url', '127.0.0.1:19112', '--store', 'memory', '--no-p2p', '--no-keyring', '--workers', '1', '--log-level', 'error', '--no-log-color']
node = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)

def query(name, gql):
    request = urllib.request.Request('http://127.0.0.1:19112/api/v0/graphql', data=json.dumps({'query': gql}).encode(), headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(request, timeout=5) as response:
            result = {'status': response.status, 'body': json.loads(response.read())}
    except urllib.error.HTTPError as error:
        result = {'status': error.code, 'body': error.read().decode()}
    except Exception as error:
        result = {'error': type(error).__name__ + ': ' + str(error)}
    row = {'name': name, 'query': gql, **result}
    records.append(row)
    print(json.dumps(row), flush=True)
    return result

try:
    for _ in range(100):
        if node.poll() is not None:
            raise RuntimeError(f'node exited {node.returncode}')
        try:
            with socket.create_connection(('127.0.0.1', 19112), timeout=.2):
                break
        except OSError:
            time.sleep(.1)
    else:
        raise RuntimeError('listener did not start')
    schema = 'type Arr { name: String scores: [Int] @index } type ArrScan { name: String scores: [Int] } type Num { value: Int tag: String } type Txt { value: String @index } type TxtScan { value: String }'
    fields = [f'f{i}' for i in range(12)]
    schema += ' type Wide @index(fields: [' + ','.join(json.dumps(f) for f in fields) + ']) { ' + ' '.join(f + ':Int' for f in fields) + ' }'
    result = subprocess.run([str(binary), '--url', '127.0.0.1:19112', 'client', 'collection', 'add', schema], capture_output=True, text=True, timeout=15)
    print('SCHEMA', result.returncode, result.stdout, result.stderr, flush=True)
    if result.returncode:
        raise RuntimeError('schema creation failed')
    for typ in ['Arr', 'ArrScan']:
        for name, values in [('empty', '[]'), ('high', '[101]'), ('low', '[1]')]:
            query('setup_' + typ + '_' + name, f'mutation {{ add_{typ}(input: {{name: "{name}", scores: {values}}}) {{ name scores }} }}')
    for typ in ['Txt', 'TxtScan']:
        query('setup_' + typ, f'mutation {{ add_{typ}(input: {{value: "2024-01-01T00:00:00Z"}}) {{ value }} }}')
    for value in [9007199254740992, 9007199254740993]:
        query('setup_Num_' + str(value), f'mutation {{ add_Num(input: {{value: {value}, tag: "{value}"}}) {{ value tag }} }}')
    query('setup_Wide', 'mutation { add_Wide(input: {' + ','.join(f + ':0' for f in fields) + '}) { f0 } }')
    for name, gql in [
        ('array_indexed_all', '{ Arr(filter: {scores: {_all: {_gt:100}}}) { name scores } }'),
        ('array_scan_all', '{ ArrScan(filter: {scores: {_all: {_gt:100}}}) { name scores } }'),
        ('numeric_gt', '{ Num(filter: {value: {_gt:9007199254740992}}) { value tag } }'),
        ('numeric_eq', '{ Num(filter: {value: {_eq:9007199254740993}}) { value tag } }'),
        ('string_indexed_eq', '{ Txt(filter: {value: {_eq:"2023-12-31T19:00:00-05:00"}}) { value } }'),
        ('string_scan_eq', '{ TxtScan(filter: {value: {_eq:"2023-12-31T19:00:00-05:00"}}) { value } }'),
        ('string_exact_indexed_eq', '{ Txt(filter: {value: {_eq:"2024-01-01T00:00:00Z"}}) { value } }'),
        ('wide_composite_prefix11', '{ Wide(filter: {' + ','.join(f + ':{_eq:0}' for f in fields[:11]) + '}) { f0 } }'),
        ('wide_composite', '{ Wide(filter: {' + ','.join(f + ':{_eq:0}' for f in fields) + '}) { f0 } }'),
        ('post_wide_health_query', '{ Num { value tag } }'),
    ]:
        query(name, gql)
finally:
    node.terminate()
    try:
        node.wait(timeout=5)
    except subprocess.TimeoutExpired:
        node.kill()
        node.wait()
    log.close()
    (root / 'results-valid.json').write_text(json.dumps({'command': command, 'node_exit': node.returncode, 'results': records}, indent=2))
    print('NODE_EXIT', node.returncode)
    print((root / 'probe-node-valid.log').read_text()[-4000:])
