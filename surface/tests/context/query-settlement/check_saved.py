"""Read a restored #329 receipt without running a Linux executable."""
import json
import sys
from pathlib import Path


def read_json(path):
    return json.loads(path.read_text())


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def inspect(root):
    source = Path(__file__).resolve().parent
    expected = read_json(source/'EXPECTED.json')
    returns = read_json(root/'mechanism/status.json')
    require(returns == dict.fromkeys(expected,0), 'mechanism status set')
    for case, forecast in expected.items():
        actor=root/'mechanism'/case
        require(read_json(actor/'actual.json') == forecast, f'{case}: reported outcomes')
        for label, text in [('stdout',forecast[2]),('stderr',forecast[3]),
                            ('controller.stdout',''),('controller.stderr','')]:
            require((actor/label).read_bytes()==text.encode(), f'{case}: {label}')
    original = root/'production-neighbors/first'
    fixed = root/'production-neighbors/corrected'
    require((original/'exit').read_text().strip()=='1' and b'Permission denied: 3' in
            (original/'good.stderr').read_bytes(), 'first FD collision was not retained')
    require((fixed/'exit').read_text().strip()=='0' and (fixed/'good.stdout').read_bytes()==b'partial\n' and
            (fixed/'good.stderr').read_bytes()==b'query: begin\n' and
            (fixed/'wrong.stdout').read_bytes()==b'' and (fixed/'wrong.stderr').read_bytes()==b'query: parent changed\n',
            'corrected production probe receipts')
    first = root/'first-adapter/normal'
    require((first/'exit').read_text() == '1\n' and (first/'cancel/observer.status').read_text() == '1\n'
            and b'selected leaf does not hold the gated provider' in (first/'cancel/observer.stderr').read_bytes(),
            'first FIFO observation did not retain its original failure')
    require((first/'original/query.stdout').read_bytes() == (first/'owned/query.stdout').read_bytes(),
            'first completed query streams differed')
    modes = {}
    for mode in ['normal','optimized']:
        record=root/'adapter'/mode
        require((record/'exit').read_text().strip()=='0',f'{mode}: unavailable adapter gate status')
        outputs=[]
        for arm in ['original','owned']:
            envelope=record/arm
            wire=(envelope/'query.stdout').read_bytes()
            require(wire.endswith(b'\n') and not (envelope/'query.stderr').read_bytes(),f'{mode} {arm}: streams')
            require((envelope/'query.status').read_text()=='0\n',f'{mode} {arm}: query status')
            result=json.loads(wire)
            want=dict(version=1, entry=result['entry'],sources=[[result['entry'],(source/'provider.vive').read_text()]],
                      interface={'procedures':[{'name':'main','params':[],'keyParams':[],'orderParams':[],'formals':[]}],
                                 'nominals':[]})
            require(result==want, f'{mode} {arm}: known interface/source')
            outputs.append(wire)
        require(outputs[0]==outputs[1],f'{mode}: armed wire differs')
        cancel=record/'cancel'
        event=read_json(cancel/'events.json')
        require(event['worker_status']==event['query_status']==9 and event['query_pid']==event['query_session']
                and len({event['worker_pid'],event['waiter_pid'],event['query_pid']})==3,f'{mode}: owned terminal statuses')
        require(all(not (cancel/f).read_bytes() for f in ['worker.stderr','worker.stdout','observer.stderr','observer.stdout']),
                f'{mode}: cancellation streams')
        require((cancel/'observer.status').read_text()=='0\n',f'{mode}: cancellation observer status')
        require((root/f'focused-{mode}/exit').read_text().strip()=='0',f'{mode}: existing controls did not complete')
        modes[mode]=len(outputs)
    return {'mechanism_cases':len(expected),'matching_query_pairs':len(modes),'cancelled_real_queries':len(modes)}


if __name__=='__main__':
    print(json.dumps(inspect(Path(sys.argv[1]))))
