"""Collect a single-engine indexed reopen receipt in a fresh local store."""
import argparse
from contextlib import contextmanager
from hashlib import file_digest
import json
from pathlib import Path
import re
import signal
import socket
import subprocess
import time

from http_replication import request


FIELDS = '_docID seq label'
INDEX = 'by_label'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def execution_fetches(response):
    if not isinstance(response, dict) or response.get('errors'):
        return None
    try:
        explain = response['data']['explain']
        operation, = explain['operationNode']
        fetches = operation['selectTopNode']['selectNode']['scanNode']['indexFetches']
    except (KeyError, TypeError, ValueError):
        return None
    return fetches if explain.get('executionSuccess') is True and type(fetches) is int and fetches >= 0 else None


def sole_label_index(indexes, engine):
    if not isinstance(indexes, list) or len(indexes) != 1 or not isinstance(indexes[0], dict):
        return False
    name, fields = ('Name', 'Fields') if engine == 'go' else ('name', 'fields')
    index = indexes[0]
    columns = index.get(fields)
    return (index.get(name) == INDEX and isinstance(columns, list) and len(columns) == 1
            and isinstance(columns[0], dict) and columns[0].get(name) == 'label')


def posting_pairs(receipt):
    require(isinstance(receipt, dict) and receipt.get('index') == INDEX, 'posting observer must identify by_label')
    rows = receipt.get('active')
    require(isinstance(rows, list) and all(isinstance(row, dict) for row in rows), 'invalid active postings')
    require(all(isinstance(row.get('label'), str) and isinstance(row.get('id'), str) for row in rows),
            'posting observer must supply string labels and IDs')
    return sorted((row['label'], row['id']) for row in rows)


@contextmanager
def server(binary, engine, store, output, processes, stage, *,
           workers=None, log_options=('--log-level', 'error')):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    address = f'127.0.0.1:{port}'
    storage = ['--store', 'badger' if engine == 'go' else 'regolith']
    if workers is not None:
        storage.extend(['--workers', str(workers)])
    argv = [str(binary), 'start', '--rootdir', str(store), '--url', address, *storage,
            '--no-p2p', '--no-keyring', '--no-telemetry', *log_options]
    log = output / f'{stage}.log'
    record = dict(stage=stage, argv=argv, log=log.name, pid=None, listening=False, signal=None, exit=None, forced=False)
    processes.append(record)
    with log.open('x') as stream:
        process = subprocess.Popen(argv, cwd=output, stdout=stream, stderr=subprocess.STDOUT)
        record['pid'] = process.pid
        try:
            deadline = time.monotonic() + 30
            while time.monotonic() < deadline:
                require(process.poll() is None, f'{stage} server exited before listening')
                try:
                    with socket.create_connection(('127.0.0.1', port), timeout=0.2):
                        break
                except OSError:
                    time.sleep(0.05)
            else:
                raise TimeoutError(f'{stage} server did not listen')
            record['listening'] = True
            yield f'http://{address}/api/v0/', address
        finally:
            if process.poll() is None:
                shutdown = signal.SIGINT if engine == 'go' else signal.SIGTERM
                process.send_signal(shutdown)
                record['signal'] = shutdown.name
            try:
                record['exit'] = process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                process.kill()
                record.update(forced=True, exit=process.wait())
    require(record['signal'] and record['exit'] == 0 and not record['forced'],
            f'{stage} server did not shut down cleanly')


def replay(binary, engine, output, report, observer=None, *, workers=None):
    store = output / 'store'
    store.mkdir()

    def lifetime(stage):
        return server(binary, engine, store, output, report['processes'], stage, workers=workers)

    def call(name, endpoint, route, body=None, *, method='POST'):
        entry = dict(name=name, method=method, route=route, request=body)
        report['requests'].append(entry)
        try:
            entry['response'] = request(endpoint, route, body, method=method)
        except (RuntimeError, OSError, ValueError) as error:
            entry['error'] = str(error)
            raise
        return entry['response']

    def query(name, endpoint, text, field):
        body = call(name, endpoint, 'graphql', {'query': text})
        data = body.get('data') if isinstance(body, dict) else None
        require(isinstance(data, dict) and not body.get('errors') and field in data,
                f'{name} GraphQL response failed')
        rows = data[field]
        require(isinstance(rows, list) and all(isinstance(row, dict) for row in rows),
                f'{name} returned invalid GraphQL rows')
        return rows

    def command(name, args, *, timeout=35):
        argv = list(map(str, args))
        row = dict(name=name, argv=argv, exit=None)
        report['commands'].append(row)
        result = subprocess.run(argv, cwd=output, text=True, capture_output=True, timeout=timeout)
        row.update(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
        require(result.returncode == 0, f'{name} exited {result.returncode}')
        return result.stdout

    def selection(label):
        return '{ Entries(filter:{label:{_eq:%s}}) { %s } }' % (json.dumps(label), FIELDS)

    def lookup(stage, endpoint, label, rows, *, indexed):
        text = selection(label)
        require(query(stage, endpoint, text, 'Entries') == rows, f'{stage} returned the wrong documents')
        try:
            response = call(f'{stage}-plan', endpoint, 'graphql', {'query': 'query @explain(type: execute) ' + text})
        except (RuntimeError, OSError, ValueError):
            response = None
        fetches = execution_fetches(response)
        matched = fetches is not None and (fetches > 0 if indexed else fetches == 0)
        report['plans'].append(dict(stage=stage, expect_indexed=indexed, index_fetches=fetches, matched=matched))

    def insert(endpoint, sequence, label):
        text = 'mutation { add_Entries(input:{seq:%d,label:%s}) { %s } }' % (sequence, json.dumps(label), FIELDS)
        row, = query(f'create-{label}', endpoint, text, 'add_Entries')
        doc_id = row.get('_docID')
        require(isinstance(doc_id, str) and doc_id and row == dict(_docID=doc_id, seq=sequence, label=label),
                f'insert {label} returned the wrong document')
        return row

    def postings(stage, expected):
        if observer:
            reply = json.loads(command(f'{stage}-postings', [observer, binary, store], timeout=90))
            require(posting_pairs(reply) == sorted(expected), f'{stage} active postings differ')
            report['postings'].append(dict(stage=stage, observed=reply))

    with lifetime('create') as (endpoint, address):
        call('create-schema', endpoint, 'collections', 'type Entries { seq: Int label: String }')
        original = insert(endpoint, 1, 'before')
        lookup('pre-index', endpoint, 'before', [original], indexed=False)
        if engine == 'go':
            flags = ['--rootdir', store, '--url', address, '--no-keyring', '--log-level', 'error']
            index_cli = [binary, 'client', 'index']
            command('create-index', [*index_cli, 'new', '--collection', 'Entries',
                                     '--fields', 'label', '--name', INDEX, *flags])
            indexes = json.loads(command('list-indexes', [*index_cli, 'list', '--collection', 'Entries', *flags]))
        else:
            call('create-index', endpoint, 'index', {'name': INDEX, 'collection': 'Entries', 'fields': ['label']})
            indexes = call('list-indexes', endpoint, 'index?collection=Entries', method='GET')
        report['sole_index'] = sole_label_index(indexes, engine)
        lookup('post-index', endpoint, 'before', [original], indexed=True)
    postings('first-stop', [('before', original['_docID'])])
    with lifetime('update') as (endpoint, _):
        lookup('reopened-original', endpoint, 'before', [original], indexed=True)
        doc_id = json.dumps(original['_docID'])
        selector = f'docID: {doc_id}' if engine == 'go' else f'docIDs: [{doc_id}]'
        text = f'mutation {{ update_Entries({selector}, input: {{label: "after"}}) {{ {FIELDS} }} }}'
        updated, = query('update-original', endpoint, text, 'update_Entries')
        require(updated == {**original, 'label': 'after'}, 'update changed the original document ID or other fields')
        inserted = insert(endpoint, 2, 'other')
        require(inserted['_docID'] != original['_docID'], 'the two inserts reused one document ID')
    postings('second-stop', [('after', updated['_docID']), ('other', inserted['_docID'])])
    with lifetime('verify') as (endpoint, _):
        require(query('old-label', endpoint, selection('before'), 'Entries') == [], 'the old label is still visible')
        lookup('new-label', endpoint, 'after', [updated], indexed=True)
        lookup('other-label', endpoint, 'other', [inserted], indexed=True)
        text = f'{{ Entries(order: {{seq: ASC}}) {{ {FIELDS} }} }}'
        require(query('ordered-rows', endpoint, text, 'Entries') == [updated, inserted], 'final rows or order differ')
    report['documents'] = dict(original=updated, inserted=inserted)
    report['logical_history'] = 'passed'
    report['indexed_work'] = 'passed' if all(plan['matched'] for plan in report['plans']) else 'unqualified'
    report['index_identity'] = 'sole-listed-index' if report.get('sole_index') else 'unqualified'
    report['active_postings'] = 'passed' if len(report['postings']) == 2 else 'unqualified'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--engine', required=True, choices=('go', 'rust'))
    parser.add_argument('--source-revision', required=True, help='declared source Git commit')
    parser.add_argument('--source-state', choices=('clean', 'modified', 'unknown'), default='unknown')
    parser.add_argument('--build-flag', action='append', default=[])
    parser.add_argument('--rust-workers', type=int, help='explicit worker count for Rust binaries that support it')
    parser.add_argument('--posting-observer', type=Path, help='program called as OBSERVER BINARY STORE after shutdown')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if not re.fullmatch('[a-f0-9]{40}', args.source_revision):
        parser.error('source revision must be a full Git commit ID')
    if args.rust_workers is not None and (args.engine != 'rust' or args.rust_workers < 1):
        parser.error('--rust-workers requires the rust engine and a positive count')
    output, binary = args.output.resolve(), args.binary.resolve()
    output.mkdir(parents=True)
    observer = args.posting_observer.resolve() if args.posting_observer else None
    report = dict(engine=args.engine, declared_source_revision=args.source_revision,
                  declared_source_state=args.source_state, declared_build_flags=args.build_flag,
                  binary=str(binary), status='running', logical_history='unqualified', indexed_work='unqualified',
                  index_identity='unqualified', active_postings='unqualified', processes=[], requests=[],
                  plans=[], postings=[], commands=[])
    try:
        report['binary_sha256'] = sha256(binary)
        replay(binary, args.engine, output, report, observer, workers=args.rust_workers)
        require(sha256(binary) == report['binary_sha256'], 'binary changed during replay')
        complete = (report['indexed_work'] == report['active_postings'] == 'passed'
                    and report['index_identity'] != 'unqualified')
        report['status'] = 'observed' if complete else 'partial'
    except (ValueError, KeyError, OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        report.update(status='failed', failure=str(error))
    finally:
        (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(report['status'], report['logical_history'], report['indexed_work'], report['active_postings'])
    return {'observed': 0, 'failed': 1, 'partial': 2}[report['status']]


if __name__ == '__main__':
    raise SystemExit(main())
