"""Derive every custody checkpoint from the pre-existing event tapes."""
import json
import subprocess
from replay import CORE, HERE, WORK, MAX

def tape_rows(mode, generation, tape):
    phase = 'ready'
    held = generation
    value = 11
    rows = []
    def emit(event, accepted=True):
        custodian = 'operation' if phase in ('op','both','after') else 'caller'
        rows.append('\t'.join(map(str,[mode,generation,event,str(accepted).lower(),phase,custodian,
                                       '-' if held is None else held,value])))
    emit('fixture_ready')
    for step in tape:
        if step in ('start','start/err'):
            accepted = step=='start'
            if accepted: phase = 'op'
            emit('submit', accepted)
        elif step=='cancel':
            phase = 'both'
            emit('cancel')
        elif step=='ack':
            if phase=='both':
                phase = 'after'
                emit('acknowledge')
            else:
                assert phase=='late'
                phase = 'done'
                emit('late_ack')
        elif step=='target':
            source = phase
            phase = 'late' if phase=='both' else 'done'
            value = 23
            emit({'op':'target_alone','after':'target_after_ack','both':'target_first'}[source])
        elif step=='target(stale)/err':
            assert phase=='op'
            emit('target_alone',False)
        elif step=='duplicate ack/err':
            assert phase=='after'
            emit('duplicate_ack',False)
        elif step=='write/new':
            assert phase=='late'
            value = 77
            emit('caller_exchange')
        elif step=='stop observing':
            assert phase=='after'
            emit('stop_observing')
        else:
            raise ValueError(step)
    # The shutdown checkpoint precedes a distinct orderly drain of the still-held operation.
    if tape[-1]=='stop observing':
        assert phase=='after'
        phase,value = 'done',23
        emit('target_after_ack')
    if phase=='done':
        if generation==MAX:
            phase,held = 'retired', None
        else:
            phase,held = 'ready', generation+1
        emit('recycle', held is not None)
    return rows

def main():
    traces = json.loads((HERE/'expectations.json').read_text())['histories']
    expected = [row for i,test in enumerate(traces)
                    for g in (0,1,2**32,MAX-1,MAX) for row in tape_rows(i,g,test['tape'])]
    reader = ['lake','env','lean','--run',HERE/'Trace.lean',WORK/'driver.vive']
    observed = subprocess.run(reader,cwd=CORE,capture_output=True,text=True,check=True).stdout
    (WORK/'reference-trace.tsv').write_text(observed)
    assert observed.splitlines()==expected
    tagged = []
    for row in expected:
        m,_,event,*_ = row.split('\t')
        continuation = m=='7' and event in ('target_after_ack','recycle')
        tagged.append(('drain' if continuation else 'tape')+'\t'+row)
    (WORK/'tape-trace.tsv').write_text('\n'.join(tagged)+'\n')
    layout = subprocess.run([*reader,'layout'],cwd=CORE,capture_output=True,text=True,check=True).stdout
    (WORK/'trace-layout.tsv').write_text(layout)
    print(len(expected),'intermediate events match the frozen tapes at five generations')
