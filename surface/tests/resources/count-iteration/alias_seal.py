"""Pure alias-receipt consistency checks against externally trusted setup facts.

The caller must establish expected from Git, the validated primary transcript,
physical inputs and the declared program before actors run. Loading an expected
mapping from the receipt itself confers no qualification authority. This module
loads no compiler, model, provider, process or file.
"""


def require(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, message):
    require(type(actual) is type(expected), message + ': type')
    if type(expected) is dict:
        require(actual.keys() == expected.keys(), message + ': fields')
        for key in expected:
            same(actual[key], expected[key], message + '.' + key)
    elif type(expected) is list:
        require(len(actual) == len(expected), message + ': length')
        for index, (left, right) in enumerate(zip(actual, expected)):
            same(left, right, message + '.' + str(index))
    else:
        require(actual == expected, message)


def validate_seal(data, expected):
    """Pure validation; expected includes a trusted, pure check_actors callback.

    The callback validates real snapshot ABIs/client streams using approved
    helpers and frozen literals. Its result is never an observed answer oracle.
    Unit callers may use explicitly non-language data/callbacks to test these
    binding primitives; that does not validate a primary or language execution.
    """
    same(sorted(data), expected['report_keys'], 'report inventory')
    for key, value in expected['bindings'].items():
        same(data[key], value, 'bound setup.' + key)
    same(data['status'], expected['sealed_status'], 'seal status')
    for key in ('failures', 'cleanup_errors', 'remaining_outputs'):
        same(data[key], [], 'failed receipt.' + key)
    same(data['first_failure'], None, 'first failure retained')
    same(data['files'], expected['files'], 'exact retained file inventory')
    same(data['projections'], expected['projections'], 'exact projection inventory')
    same(data['primary_physical_checks'], expected['primary_checks'], 'primary physical checks')

    specs = expected['plan']
    require(callable(expected['check_actors']), 'missing trusted actor validator')
    same(len(expected['launchers']), len(specs), 'declared launcher count')
    same(len(data['commands']), len(specs), 'actor count')
    for spec, command, launcher in zip(specs, data['commands'], expected['launchers']):
        same(sorted(command), ['argv', 'cwd', 'kind', 'label', 'launcher_argv', 'outcome',
                               'returncode', 'stderr', 'stdout', 'timeout'], 'actor fields')
        for key in ('label', 'argv', 'cwd', 'timeout', 'kind'):
            same(command[key], spec[key], 'actor identity.' + key)
        same(command['launcher_argv'], launcher, 'actual launcher')
        same(command['outcome'], 'completed', 'actor outcome')
        same(command['returncode'], 0, 'actor return code')
        require(type(command['stdout']) is str and type(command['stderr']) is str, 'actor streams must be text')
    expected['check_actors'](data['commands'], expected['files'])

    setup = expected['setup_git']
    end = len(setup)
    same(data['setup_git_end'], end, 'setup Git boundary')
    same(data['git_commands'][:end], setup, 'ordered setup Git program/outputs')
    require(len(setup) >= 2, 'missing initial setup guard')
    count = len(specs)
    spans = [[0, 2]] + [[end + n*2, end + n*2 + 2] for n in range(2*count + 1)]
    phases = ['initial', *(phase + ':' + spec['label'] for spec in specs
                          for phase in ('before', 'after')), 'final']
    same(len(data['guards']), len(phases), 'guard count')
    same(len(data['git_commands']), end + 4*count + 2, 'Git operation count')
    for index, (guard, phase, span) in enumerate(zip(data['guards'], phases, spans)):
        same(guard, dict(phase=phase, first=span[0], last=span[1],
                        protected=expected['protected_initial' if index == 0 else 'protected_after_setup']),
             'guard identity/span/protected inventory')
        same(data['git_commands'][span[0]:span[1]], expected['guard_git'], 'raw Git guard')

    cleanup = data['cleanup']
    same(len(cleanup), len(expected['cleanup_after']), 'cleanup count')
    for row, last in zip(cleanup, expected['cleanup_after']):
        same(sorted(row), ['absent', 'after', 'allocated_bytes', 'bytes', 'consumers',
                           'path', 'process_inspections', 'removed'], 'cleanup fields')
        same(row['path'], last['path'], 'cleanup path')
        same(row['after'], last['after'], 'cleanup last consumer')
        same(row['consumers'], [], 'active consumers')
        same(row['removed'], True, 'output removed')
        same(row['absent'], True, 'output absent')
        for key in ('bytes', 'allocated_bytes'):
            require(type(row[key]) is int and row[key] > 0, 'positive cleanup measurement: ' + key)
        require(type(row['process_inspections']) is list, 'cleanup inspections must be a list')
        seen = set()
        for inspection in row['process_inspections']:
            same(sorted(inspection), ['identity', 'matched', 'pid'], 'inspection fields')
            require(type(inspection['pid']) is int and inspection['pid'] > 0
                    and inspection['pid'] not in seen, 'invalid/duplicate inspected PID')
            seen.add(inspection['pid'])
            same(inspection['identity'], 'cmdline-fallback', 'inspection identity')
            same(inspection['matched'], False, 'active fallback match cannot qualify retirement')
    same(data['recovered_bytes'], sum(row['bytes'] for row in cleanup), 'logical cleanup total')
    same(data['recovered_allocated_bytes'], sum(row['allocated_bytes'] for row in cleanup), 'allocated cleanup total')
    return True
