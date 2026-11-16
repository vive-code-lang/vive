"""Candidate-only direct owning provider returns; no compiler-derived oracles.

The public contract/client recipe and writer stimuli are attributed in CONTRACT.md.
Current admission must still refuse the authored carrier boundary.
"""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RECIPE = HERE.parent/'public-owning-contracts/sources.py'
_spec = importlib.util.spec_from_file_location('owning_return_contract_recipe', RECIPE)
contracts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(contracts)

PROPOSED_RULE = 'S-MODULE-014'  # Unallocated candidate; no spec change or reservation.
CURRENT_REFUSAL = ('S_UNSUPPORTED',
                   'authored owning outcome returns require a separate Source carrier profile')
DIRECT = '''relay(take owner:w.Dirty)->w.WriteState {
  return w.flush_outcome(owner);
}
'''
GUARDED = '''relay(take owner:w.Dirty,gate:Guard)->w.WriteState {
  checked := Tiny(gate);
  return w.flush_outcome(owner);
}
'''
CALL = 'match w.flush_outcome(dirty) {'


def client_source(kind='private-direct'):
    """Literal adaptation, retaining every authored settlement/error policy."""
    text = contracts.client_source()
    helper = DIRECT
    if kind == 'public-direct':
        helper = 'pub '+DIRECT
    elif kind in ('scalar-extra', 'caller-argument-trap'):
        helper = GUARDED
        actual = 'guard' if kind == 'scalar-extra' else 'Guard(Tiny(guard))'
        text = contracts.replace_once(text, '          checked := Tiny(guard);\n', '')
        text = contracts.replace_once(text, CALL, 'match relay(dirty,'+actual+') {')
        return text+'\n'+helper
    elif kind != 'private-direct':
        raise ValueError('unknown frozen candidate: '+kind)
    return contracts.replace_once(text, CALL, 'match relay(dirty) {')+'\n'+helper


def materialize(root, *, client=None, contract=contracts.CONTRACT):
    return contracts.materialize(root, contract=contract,
                                 client=client_source() if client is None else client)


# Admission forecasts only. These are not marked skipped/passing future tests.
ACCEPTED = ('private-direct', 'public-direct', 'scalar-extra', 'caller-argument-trap')
REFUSED = (
    dict(id='wrong-result-nominal', old='->w.WriteState {', new='->w.TwinState {',
         contract_append='\npub sum TwinState { Cleaned(Clean), DirtyLeft(Dirty,Code), NoReceipt(Uncertain,Code) }\n',
         code='S_TYPE', reason='equal arms/physical layout do not unify named outcomes'),
    dict(id='wrong-input-owner', old='relay(take owner:w.Dirty)',
         new='relay(take owner:w.Clean)', code='S_TYPE',
         reason='Clean cannot satisfy the Dirty provider input'),
    dict(id='implicit-take', old='relay(take owner:w.Dirty)',
         new='relay(owner:w.Dirty)', code='S_RESOURCE', reason='take must be explicit'),
    dict(id='post-take-reuse', old='  return w.flush_outcome(owner);',
         new='  settled := w.discard_dirty(owner);\n  return w.flush_outcome(owner);',
         code='S_RESOURCE', reason='the exact input was already consumed'),
    dict(id='caller-post-take-reuse', old='Cleaned(empty) => { return finished',
         new='Cleaned(empty) => { again := w.discard_dirty(dirty); return finished',
         code='S_RESOURCE', reason='relay return never restores caller Dirty'),
    dict(id='two-owner-inputs', old='relay(take owner:w.Dirty)',
         new='relay(take owner:w.Dirty,take other:w.Clean)', code='S_RESOURCE',
         reason='one ordinary incoming owner remains the bounded convention'),
    dict(id='record-extra', old='relay(take owner:w.Dirty)',
         new='relay(take owner:w.Dirty,meta:Metadata)', append='\nrecord Metadata { ready:Bool; }\n',
         code='S_UNSUPPORTED', reason='extra inputs must be scalar value contracts'),
    dict(id='stored-carrier-return', old='  return w.flush_outcome(owner);',
         new='  state := w.flush_outcome(owner);\n  return state;', code='S_UNSUPPORTED',
         reason='local carrier returns require a separate move/return contract'),
    dict(id='inferred-return', old='relay(take owner:w.Dirty)->w.WriteState',
         new='relay(take owner:w.Dirty)', code='S_UNSUPPORTED',
         reason='this candidate requires an explicit exact result contract'),
    dict(id='wrong-finalizer', contract_old='pub resource Dirty using drop_dirty;',
         contract_new='pub resource Dirty using drop_clean;', code=('S_RESOURCE', 'S_LIBRARY'),
         reason='owning return cannot weaken the existing checked finalizer obligation'),
    dict(id='private-payload', contract_old='pub domain Code =',
         contract_new='domain Code =', code='S_VISIBILITY',
         reason='public named output retains complete public payload closure'),
)


def refused_source(row):
    client, contract = client_source(), contracts.CONTRACT
    if 'old' in row:
        client = contracts.replace_once(client, row['old'], row['new'])
    if row['id'] == 'record-extra':
        client = contracts.replace_once(client, 'match relay(dirty) {', 'match relay(dirty,Metadata(true)) {')
    if 'contract_old' in row:
        contract = contracts.replace_once(contract, row['contract_old'], row['contract_new'])
    return client+row.get('append', ''), contract+row.get('contract_append', '')


EXCLUDED = {
    'incoming-sum': '''drain(take state:w.WriteState)->Score {
  match state {
    Cleaned(clean) => { done := w.close_clean(clean); return 0; }
    DirtyLeft(dirty,code) => { done := w.discard_dirty(dirty); return 0; }
    NoReceipt(unknown,code) => { done := w.release_unknown(unknown); return 0; }
  }
}
''',
    'forwarding-alias': 'relay = w.flush_outcome();\n',
}

# Literal transfer obligations, authored before implementation/execution. Every
# trap/refusal publishes no word, preserves sentinel, and leaves no live owner.
OUTPUT_SENTINEL = 987654321
TRANSFER_COMMON = dict(ok=False, words=[], physical_output=OUTPUT_SENTINEL,
                       final_live=False, physical_close_attempts=1, physical_closes=1,
                       retry_calls=0, resolve_calls=0)
TRANSFER = (
    dict(id='caller-argument-trap', source='caller-argument-trap', inputs=[17,33,0,1],
         flush=0, cleanup='writer_contract.drop_dirty', actor='caller', sink=[],
         dirty_discards=1, unknown_releases=0, clean_closes=0),
    dict(id='helper-before-return-trap', source='scalar-extra', inputs=[17,33,0,1],
         flush=0, cleanup='writer_contract.drop_dirty', actor='relay', sink=[],
         dirty_discards=1, unknown_releases=0, clean_closes=0),
    dict(id='consumed-Core-refusal', source='private-direct', inputs=[17,33,0,0],
         flush=1, cleanup=None, actor='provider', sink=[], provider_discards=1,
         dirty_discards=1, unknown_releases=0, clean_closes=0),
    dict(id='returned-Code64', source='private-direct', inputs=[17,33,0,0],
         flush=1, cleanup='writer_contract.drop_uncertain', actor='selected-result', sink=[],
         dirty_discards=0, unknown_releases=1, clean_closes=0),
)

# Informed reuse only: original six source-independent writer histories and wire
# literals stay authoritative in these files, not compiler output or a new cohort.
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'
COHORTS = (
    ('CASES.json', 'ad72cdb1a', 6),
    ('WIRE.json', 'ad72cdb1a', 6),
    ('CLEANUP-CONTROLS.json', '58f0c8d1d', 3),
)
WIRE_WORDS = (0, 290816, 524288, 524288, 786880, 1048576)
CLOSE_ERR7 = dict(inputs=[17,33,0,0], words=[2125824],
                  note='Cleaned then consuming close Err7; scripted score-only holdout')
