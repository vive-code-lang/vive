"""Separately authored manual adapters and a dimension-only native observer."""
from importlib import import_module

observer = import_module('surface.tests.libraries.multi-output.admission.argument_observer')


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
