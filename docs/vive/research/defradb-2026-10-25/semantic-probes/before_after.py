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
out = []
log = (root / 'before-after-node.log').open('w')
node_command = [str(binary), 'start', '--rootdir', str(root / 'before-after-node'), '--url', '127.0.0.1:19113', '--store', 'memory', '--no-p2p', '--no-keyring', '--workers', '1', '--log-level', 'error', '--no-log-color']
node = subprocess.Popen(node_command, stdout=log, stderr=subprocess.STDOUT)

def cli(args):
    command = [str(binary), '--url', '127.0.0.1:19113', 'client'] + args
    result = subprocess.run(command, capture_output=True, text=True, timeout=15)
    row = {'command': command, 'exit_code': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr}
    out.append(row)
    print(json.dumps({'command': args[:3], 'exit_code': result.returncode, 'stderr': result.stderr}), flush=True)
    if result.returncode:
        raise RuntimeError('CLI operation failed')

def query(label, text):
    req = urllib.request.Request('http://127.0.0.1:19113/api/v0/graphql', data=json.dumps({'query': text}).encode(), headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=5) as response:
            result = {'status': response.status, 'body': json.loads(response.read())}
    except urllib.error.HTTPError as error:
        result = {'status': error.code, 'body': error.read().decode()}
    row = {'label': label, 'query': text, **result}
    out.append(row)
    print(json.dumps(row), flush=True)

try:
    for _ in range(100):
        if node.poll() is not None:
            raise RuntimeError('node exited')
        try:
            with socket.create_connection(('127.0.0.1', 19113), timeout=.2):
                break
        except OSError:
            time.sleep(.1)
    else:
        raise RuntimeError('node not listening')
    cli(['collection', 'add', 'type Arr { name: String scores: [Int] } type Num { value: Int tag: String } type Txt { value: String }'])
    for name, values in [('empty', '[]'), ('high', '[101]'), ('low', '[1]')]:
        query('setup_Arr_' + name, f'mutation {{ add_Arr(input: {{name: "{name}", scores: {values}}}) {{ name scores }} }}')
    for value in [9007199254740992, 9007199254740993]:
        query('setup_Num_' + str(value), f'mutation {{ add_Num(input: {{value: {value}, tag: "{value}"}}) {{ value tag }} }}')
    query('setup_Txt', 'mutation { add_Txt(input: {value: "2024-01-01T00:00:00Z"}) { value } }')
    probes = [('Arr', 'scores', '{ Arr(filter: {scores: {_all: {_gt:100}}}) { name scores } }'), ('Num', 'value', '{ Num(filter: {value: {_gt:9007199254740992}}) { value tag } }'), ('Txt', 'value', '{ Txt(filter: {value: {_eq:"2023-12-31T19:00:00-05:00"}}) { value } }')]
    for typ, field, text in probes:
        query(typ + '_before', text)
        query(typ + '_before_explain', text.replace('{ ', 'query @explain(type: execute) { ', 1))
        cli(['index', 'new', '--collection', typ, '--fields', field])
        query(typ + '_after', text)
        query(typ + '_after_explain', text.replace('{ ', 'query @explain(type: execute) { ', 1))
        query(typ + '_unfiltered_after', '{ ' + typ + ' { ' + ('name scores' if typ == 'Arr' else 'value') + ' } }')
        if typ == 'Txt':
            exact = '{ Txt(filter: {value: {_eq:"2024-01-01T00:00:00Z"}}) { value } }'
            query('Txt_exact_after', exact)
            query('Txt_exact_after_explain', exact.replace('{ ', 'query @explain(type: execute) { ', 1))
        time.sleep(.2)
        query(typ + '_after_repeat', text)
finally:
    node.terminate()
    try:
        node.wait(timeout=5)
    except subprocess.TimeoutExpired:
        node.kill()
        node.wait()
    log.close()
    (root / 'results-before-after.json').write_text(json.dumps({'node_command': node_command, 'node_exit': node.returncode, 'records': out}, indent=2))
