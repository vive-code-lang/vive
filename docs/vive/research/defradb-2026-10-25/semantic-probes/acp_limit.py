import json
import pathlib
import os
import socket
import subprocess
import time
import urllib.error
import urllib.request

root = pathlib.Path(__file__).parent
binary = pathlib.Path(os.environ.get('DEFRA_PROBE_BINARY', str(root / 'defra')))
records = []
log = (root / 'acp-limit-node.log').open('w')
command = [str(binary), 'start', '--rootdir', str(root / 'acp-limit-node'), '--url', '127.0.0.1:19114', '--store', 'memory', '--no-p2p', '--no-keyring', '--workers', '1', '--document-acp-type', 'local', '--log-level', 'error', '--no-log-color']
node = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)

def cli(label, args, key=None):
    cmd = [str(binary), '--url', '127.0.0.1:19114', 'client']
    if key is not None:
        cmd += ['--identity', key]
    cmd += args
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
    row = {'label': label, 'args': args, 'identity': 'owner' if key else 'anonymous', 'exit_code': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr}
    records.append(row)
    print(json.dumps(row), flush=True)
    if result.returncode:
        raise RuntimeError('CLI failed: ' + label)
    return json.loads(result.stdout)

def query(label, text):
    req = urllib.request.Request('http://127.0.0.1:19114/api/v0/graphql', data=json.dumps({'query': text}).encode(), headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=5) as r:
            result = {'status': r.status, 'body': json.loads(r.read())}
    except urllib.error.HTTPError as e:
        result = {'status': e.code, 'body': e.read().decode()}
    row = {'label': label, 'query': text, **result}
    records.append(row)
    print(json.dumps(row), flush=True)

try:
    for _ in range(100):
        if node.poll() is not None:
            raise RuntimeError('node exited')
        try:
            with socket.create_connection(('127.0.0.1',19114),timeout=.2):
                break
        except OSError:
            time.sleep(.1)
    else:
        raise RuntimeError('node not listening')
    identity = subprocess.run([str(binary), 'identity', 'new', '--type', 'secp256k1', '--output', 'json'],capture_output=True,text=True,check=True)
    key = json.loads(identity.stdout)['PrivateKey']
    policy = '''name: query_limit_test
description: Local probe policy
resources:
  - name: users
    permissions:
      - name: read
        expr: reader
      - name: update
        expr: updater
      - name: delete
        expr: deleter
    relations:
      - name: reader
        types: [actor]
      - name: updater
        types: [actor]
      - name: deleter
        types: [actor]
'''
    added = cli('add_policy', ['acp', 'document', 'policy', 'add', policy], key)
    policy_id = added.get('PolicyID', added.get('policyID'))
    schema = f'type Users @policy(id:"{policy_id}", resource:"users") {{ name: String age: Int }}'
    cli('add_schema', ['collection', 'add', schema], key)
    query('add_public', 'mutation { add_Users(input:{name:"Zpublic",age:2}){name age} }')
    cli('add_private', ['query', 'mutation { add_Users(input:{name:"Aprivate",age:1}){name age} }'], key)
    text='{ Users(order:{name:ASC},limit:1){name age} }'
    query('before_index', text)
    query('before_index_unlimited', '{ Users(order:{name:ASC}){name age} }')
    cli('create_index', ['index','new','--collection','Users','--fields','name'])
    query('after_index', text)
    query('after_index_explain', text.replace('{ ', 'query @explain(type: execute) { ',1))
    query('after_index_unlimited', '{ Users(order:{name:ASC}){name age} }')
    cli('after_index_owner', ['query',text],key)
    time.sleep(.2)
    query('after_index_repeat', text)
finally:
    node.terminate()
    try:
        node.wait(timeout=5)
    except subprocess.TimeoutExpired:
        node.kill();node.wait()
    log.close()
    (root/'results-acp-limit.json').write_text(json.dumps({'command':command,'node_exit':node.returncode,'records':records},indent=2))
