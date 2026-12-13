"""Input settings and independent wire expectations for the file actor."""
FLOWS = {'early-ok': 0, 'early-err': 1, 'guard-before-open': 2,
         'guard-after-open': 3, 'read-then-guard': 4}
TAGS = {'Ok': 0, 'Operation': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}


def inputs(case):
    return [FLOWS[case['flow']], case['value']]


def controls(case):
    result = []
    for key in ('open', 'read', 'close'):
        value = case[key]
        result.extend([int('err' in value), next(iter(value.values())) or 0])
    return result


def reference_expected(case):
    """Encode literal expected results, without executing a cleanup algorithm."""
    e = case['expected']
    words = []
    if e['status'] == 'returned':
        tag = TAGS[e['variant']]
        if e['variant'] == 'Both':
            words = [tag, e['primary'], e['secondary']]
        else:
            words = [tag, e['value'] if tag == 0 else e['error'], 0]
    return {'inputs': inputs(case), 'ok': e['status'] == 'returned',
            'words': words, 'fault': None}
