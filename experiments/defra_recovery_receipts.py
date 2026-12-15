"""Join the interrupted-recovery supplement to its exact saved development pilot."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from .defra_transaction_receipts import PROFILES, add_identity_options, audit, require, same, unique

CASES = ('short-header', 'short-payload', 'short-last', 'retry-ack', 'cut-before', 'cut-after', 'replay-ack')


def check_retry(case, row, offset, size):
    acknowledged = case in ('retry-ack', 'replay-ack')
    count = {'short-header': 20, 'short-last': size - 1}.get(case, size // 2)
    require(type(offset) is int and offset >= 0 and size // 2 > 21, 'invalid group boundary')
    resume, end = offset + count, offset + size
    same(row['retry'], dict(method='pwrite64', file='wal_000001.log', offset=offset, requested=size,
                            returned=count, resume=resume, remaining=size-count, file_length=resume),
         'retry boundary')
    same(row['after_writer_length'], end if acknowledged else resume, 'writer length')
    exits = dict(writer=-9, stock=0, second=0)
    require(('debugger_exit' in row) == (case == 'replay-ack'), 'unexpected debugger record')
    if case in ('cut-before', 'cut-after'):
        exits['recovery'] = -9
        same(row['recovery'], dict(method='ftruncate64', length=offset, before=resume,
                                  after=offset if case == 'cut-after' else resume), 'truncation boundary')
    elif case == 'replay-ack':
        exits['recovery'] = 'killed by debugger'
        same(row['debugger_exit'], 0, 'debugger exit')
        start = row['recovery']['offset']
        require(type(start) is int and offset < start < end, 'read outside acknowledged group')
        same(row['recovery'], dict(method='pread64', offset=start, requested=end-start, received=end-start),
             'replay read')
    else:
        require('recovery' not in row, 'unexpected recovery stop')
    same(row['exit'], exits, 'process exits')
    require(row['commit'] == ('ack' if acknowledged else 'disconnected'), 'incorrect acknowledgment')
    return 'new' if acknowledged else 'old'


def check_supplement(original, supplement, *, sources_sha256=None, binaries=None):
    parent = audit(original, sources_sha256=sources_sha256, binaries=binaries)
    digests = {}

    def read(directory, name):
        raw = (directory / name).read_bytes()
        digests[name] = sha256(raw).hexdigest()
        return json.loads(raw, object_pairs_hook=unique)

    read(supplement, 'sources.json')
    require(digests['sources.json'] == parent['receipt_sha256']['sources.json'], 'different pilot binaries')
    baseline = read(original, 'consumer/transactions-stock.json')
    require(digests['consumer/transactions-stock.json'] == parent['receipt_sha256']['consumer/transactions-stock.json'],
            'stock control changed during review')
    size = baseline['wal-before']['wal']['requested']
    # The original pilot observed a complete new state after the unacknowledged
    # full write. It is a data oracle, not an acknowledgment guarantee.
    require(baseline['wal-after']['state'] == 'new', 'no stock new-state control')
    controls = {state: {k: v for k, v in baseline[name].items() if k not in ('commit', 'exit', 'wal')}
                for state, name in [('old', 'wal-before'), ('new', 'wal-after')]}
    offset = None
    for arm in PROFILES:
        rows = read(supplement, arm + '.json')
        require(set(rows) == set(CASES), 'incomplete recovery inventory')
        if arm == 'stock':
            offset = rows['short-header']['retry']['offset']
        for case in CASES:
            row = rows[case]
            state = check_retry(case, row, offset, size)
            data = {k: v for k, v in row.items() if k not in ('commit', 'exit', 'retry', 'after_writer_length',
                                                            'recovery', 'debugger_exit')}
            same(data, controls[state], arm + '/' + case + ': stock data mismatch')
    stock = read(original, 'consumer/replication-stock.json')['stock_to_installed']
    require(stock['status'] == 'passed' and stock['automatic_convergence'] is True
            and len(stock['nodes']) == 2, 'no converged stock control')
    same(stock['automatic'], stock['reopened'], 'stock convergence')
    same(read(supplement, 'replicas.json'), dict(default_to_native=stock, native_to_default=stock),
         'replica history mismatch')
    return dict(scope='saved-recovery-supplement', histories=len(CASES)*len(PROFILES), replica_pairs=2,
                group_offset=offset, group_bytes=size, receipt_sha256=digests,
                sources_digest_checked=parent['sources_digest_checked'],
                verified_binary_sha256=parent['verified_binary_sha256'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('original', type=Path, help='original pilot receipts directory')
    parser.add_argument('supplement', type=Path, help='supplemental receipts directory')
    add_identity_options(parser)
    args = parser.parse_args()
    try:
        print(json.dumps(check_supplement(args.original, args.supplement,
                                          sources_sha256=args.sources_sha256, binaries=args.binaries),
                         sort_keys=True))
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as error:
        parser.exit(1, f'rejected: {error}\n')
