"""Additive pure input stimuli; no expected output, compiler or host-state reads."""


def source(recipe, script, fault_kind, *, repo):
    text = recipe.reference_provider(script,repo)
    if fault_kind == 0:
        return text
    if fault_kind == 1:
        if script['read_error_at'] == 1:
            raise ValueError('Byte256 needs successful read at index1')
        before = 'read:\n  sub data handle 100\n  pack reader handle\n'
        after = '''read:
  eq index 1 -> fault_byte regular_byte
fault_byte:
  set data 256
  jump read_value_ready
regular_byte:
  sub data handle 100
read_value_ready:
  pack reader handle
'''
    elif fault_kind == 2:
        if script['read_error_at'] != 1:
            raise ValueError('Code64 needs refused read at index1')
        before = 'refused:\n  set data 6\n  pack reader handle\n'
        after = 'refused:\n  set data 64\n  pack reader handle\n'
    else:
        raise ValueError('exact fault profile0/1/2 required')
    if text.count(before) != 1:
        raise ValueError('one exact pure read-provider mutation required')
    return text.replace(before,after,1)
