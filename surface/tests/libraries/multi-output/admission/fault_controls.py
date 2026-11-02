"""Separately authored manual adapters and a dimension-only native observer."""
from importlib import import_module

observer = import_module('surface.tests.libraries.multi-output.admission.argument_observer')


def validate_fault_sites(family, sites, provider):
    expected = set()
    procedure = None
    for number, line in enumerate(family['provider'].splitlines(), 1):
        fields = line.split()
        if fields[:1] == ['proc']:
            procedure = fields[1]
        elif fields[:2] == ['private', 'proc']:
            procedure = fields[2]
        elif fields == ['fault']:
            expected.add((procedure, provider + ':' + str(number)))
    actual = set()
    symbols = {}
    for site in sites:
        assert set(site) == {'source_procedure', 'procedure', 'location'}
        key = site['source_procedure'], site['location']
        assert key not in actual and isinstance(site['procedure'], str) and site['procedure']
        actual.add(key)
        if site['source_procedure'] in symbols:
            assert symbols[site['source_procedure']] == site['procedure']
        symbols[site['source_procedure']] = site['procedure']
    assert actual == expected


FAULT_DIAGNOSTIC = "fault in procedure"


def recorded_diagnostic(report):
    # The retained transcripts store the compiler diagnostic verbatim.
    if "fault_diagnostic" not in report:
        return "fault in value procedure"
    assert report["fault_diagnostic"] == FAULT_DIAGNOSTIC
    return FAULT_DIAGNOSTIC


def reference_answer(case, provider, sites, diagnostic=FAULT_DIAGNOSTIC):
    fault = case['fault']
    message = None
    if fault:
        location = provider + ':' + str(fault['line'])
        matching = [s for s in sites if (s['source_procedure'], s['location']) == (fault['procedure'], location)]
        assert len(matching) == 1
        message = location + ": " + diagnostic + " '" + matching[0]['procedure'] + "'"
    return dict(inputs=case['inputs'], ok=case['ok'], words=case['words'], fault=message)


def native_observer(inputs, outputs):
    # The boolean ABI does not expose a fault diagnostic. Do not print a false
    # null diagnostic that could be mistaken for parity with Reference.
    text = observer.render(inputs, outputs)
    field = r',\"fault\":null'
    assert text.count(field) == 1
    return text.replace(field, '')


def manual(family, entry):
    empty = family['kind'].startswith('empty')
    dynamic = family['inputs'] == 1
    output_names = ['tag'] if entry == 'ignore' or empty else ['tag', 'first', 'second', 'third']
    args = (['mode:word'] if dynamic else []) + [name + '?:word' for name in output_names]
    end = 'mode' if dynamic else '-'
    lines = ['import ../provider.vive', 'proc observe in ' + ' '.join(args) +
             ' ok ' + ('mode ' if dynamic else '') + ' '.join(output_names) + ' err ' + end]
    locals_ = (['copy:word'] if dynamic else []) + ([] if empty else ['f?:word', 'a?:word', 'b?:word'] +
               ([] if family['layout'] == 'shared' else ['code?:word']))
    if locals_:
        lines.append('  locals ' + ' '.join(locals_))
    if dynamic:
        lines += ['  le mode 9 ?', '  set copy mode']
    actuals = (['copy'] if dynamic else []) + ([] if empty else ['f', 'a', 'b'] +
              ([] if family['layout'] == 'shared' else ['code']))
    lines += ['  call deliver ' + ' '.join(actuals) + ' -> selected refused', 'selected:']
    if not empty:
        lines += ['  le f 1 ?', '  le a 9 ?', '  le b 9 ?']
    if entry == 'ignore':
        lines.append('  set tag 7')
    else:
        lines.append('  set tag ' + str(family['order'].index('Ok')))
        if not empty:
            lines += ['  set first f', '  set second a', '  set third b']
    lines += ['  return ok', 'refused:']
    if not empty:
        lines.append('  le ' + ('a' if family['layout'] == 'shared' else 'code') + ' 9 ?')
    if entry == 'ignore':
        lines.append('  set tag 7')
    else:
        lines.append('  set tag ' + str(family['order'].index('Err')))
        if not empty:
            lines += ['  set first ' + ('a' if family['layout'] == 'shared' else 'code'),
                      '  set second 0', '  set third 0']
    return '\n'.join(lines + ['  return ok', 'end', ''])
