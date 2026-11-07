"""Bounded E05 packet materializer; no compiler/provider/model execution."""
import argparse
import hashlib
import json
from pathlib import Path
import stat
import subprocess

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
CORE_GIT='c3536d893cb593494159e5b76d5b5329f6f5a9f2'
CORE_INVENTORY='surface/tests/context/focused-edits/core-controls/materialized.json'
CASE='E05-retained-helper-error-zero'
SURFACE_BLOB='adb5afc0000102f213ec1c3a75bde0649f2e8ca4'
CORE_BLOB='3584770d0755749ec1e9fc6cb5b2ab3c286901a3'
PROVIDER_BLOB='aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614'
AUDITED={
 'F.jsonl':(877,'198992830b417285300bf3be641dca2b29d59a0f','1e5d79bc163d8f637aa557dd07966614134d2ebfc4cbfd8457a98056a1daa3a2'),
 'W.jsonl':(9467,'5f349ebebc9ef45ea50cfedfa0b5ed1b0d912eb5','f6118539a20b3f93b460d97e0e5de6fb31eaed89aaf2b938d0f9355fd6c55bd2'),
 'R.jsonl':(10440,'32069fce6282ad440f4de1952376da5b5b4f7b48','44c589fa7e57b0397797b7425c7871cf39edda1c45201cd4c07c932777c5b23d'),
 'expanded.jsonl':(9467,'5f349ebebc9ef45ea50cfedfa0b5ed1b0d912eb5','f6118539a20b3f93b460d97e0e5de6fb31eaed89aaf2b938d0f9355fd6c55bd2'),
 'request.json':(613,'1de19aa5fd7798254f9e7fd41b30816b50742258','0807cab703e4a304e0ee55f9a15dc03ba6da5d62dd754c35fa47b21bcb6190a8'),
 'expected.json':(7991,'57f1bfabc374569ec8350b92d604005f9139095b','d8e0b0bae4ec93290df9b7649342433c9a8f906adb985628108b99ac4da5434b')}
ORDER=[('surface-full','surface','full'),('core-full','core','full'),
       ('core-focused','core','focused'),('surface-focused','surface','focused')]
FOCUS_SELECTORS={
 ('core-focused','core_before'):'import provider.vive plus complete procedures settle, relay, run, including every label and unwind/failed tail, in original order; omit only complete idle procedure and surrounding redundant separator LF',
 ('surface-focused','surface_before'):'exact original lines1..42 and51..53, original order, LF plus final LF; omit only idle lines43..50',
 ('surface-focused','focused_F_preparation'):'exact independently verified F bytes, including its real reference framing if part of the approved presentation; never substitute facts-only signatures for caller code'}
CORE_IDLE=b'proc idle in val limit:word tag?:word payload?:word ok = tag payload err =\n  le limit 3 else failed\n  set tag 0\n  set payload 0\n  return ok\nfailed:\n  return err\nend\n\n'
SOURCE_IDLE=b'pub idle(limit:Count) -> Result[Total,Code] {\n  for i in 0..limit {\n    while false {\n      continue;\n    }\n  }\n  return Ok(0);\n}\n'
CORE_HEADERS=[b'private proc settle in h:Reader val kind:word val work:word tag?:word payload?:word ok tag payload err -\n',
 b'private proc relay in h:Reader tag?:word payload?:word ok h tag payload err h\n',
 b'proc run in val limit:word tag?:word payload?:word ok = tag payload err =\n']
CORE_TAIL=b'unwind:\n  drop data\n  call close_reader h data -> failed failed\nopen_error:\n  le data 63 else failed\n  set tag 1\n  set payload data\n  return ok\nfailed:\n  return err\nend\n'
FOCUS_NOTE=('These are excerpts of the fixed full before program, not a replacement module. '
            'Omitted idle remains unchanged in the complete candidate. Original locations and ordinals '
            'refer to the retained full source. Tools are disabled; no in-run expansion is available.')
FACT_NOTE=('The following F is a historical internal E05-before observation only. It does not establish '
           'current source/provider/compiler/query freshness, public facts authority or permission to edit. '
           'The full real authored caller/helper context is supplied separately. W/R are offline audit evidence only.')
SURFACE_SPAN_NOTE=('Source excerpt ranges are original full-source lines1..42 followed by51..53; '
                   'only unchanged idle at43..50 is omitted. relay keeps original function ordinal5, '
                   'and its return is statement0 with head span[52,3,52,9] in the complete53-line baseline. '
                   'Do not renumber these identities from the concatenated excerpt.')


def need(value,message):
    if not value: raise ValueError(message)


def same(a,b,message):
    need(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),message)


def identity(raw):
    return dict(bytes=len(raw),blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
                sha256=hashlib.sha256(raw).hexdigest())


def decode(raw):
    def pairs(items):
        value={}
        for key,item in items:
            need(key not in value,'duplicate JSON key: '+key); value[key]=item
        return value
    def invalid(value): raise ValueError('noninteger/nonfinite metadata: '+value)
    return json.loads(raw,object_pairs_hook=pairs,parse_float=invalid,parse_constant=invalid)


def fields(value,expected,label):
    need(type(value) is dict and set(value)==set(expected),'unknown/missing '+label+' fields')


def read(path,records):
    need(path.is_absolute() and path.resolve()==path,'canonical input path required: '+str(path))
    before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=65536,'unsafe/large input')
    raw=path.read_bytes(); raw.decode('utf-8'); after=path.lstat()
    values=lambda s:[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]
    same(values(before),values(after),'input changed while reading')
    records[path]=(raw,values(before))
    return raw


def block(label,raw):
    return label.encode()+b'\n```text\n'+raw+(b'' if raw.endswith(b'\n') else b'\n')+b'```\n'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--recipes',required=True,type=Path)
    p.add_argument('--recipe-blob',required=True,help='Root-selected frozen Git blob, outside offered recipe data')
    p.add_argument('--selection-dir',required=True,type=Path)
    p.add_argument('--core-before',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    args=p.parse_args()
    for name in ('recipes','selection_dir','core_before','output'):
        setattr(args,name,getattr(args,name).absolute())
    need(len(args.recipe_blob)==40 and all(c in '0123456789abcdef' for c in args.recipe_blob),'fixed recipe blob required')
    need(args.output.resolve()==args.output and not args.output.exists(),'fresh canonical output required')
    need(args.selection_dir.resolve()==args.selection_dir,'canonical selection directory required')
    need(not args.output.is_relative_to(args.selection_dir) and not args.output.is_relative_to(args.core_before.parent),
         'output must not modify an original input directory')
    names=set(AUDITED)|{'selection.json','surface-before.vive','provider.vive'}
    need({p.name for p in args.selection_dir.iterdir()}==names,'unknown/missing selection input')
    inputs={}; script=Path(__file__).resolve(); script_raw=read(script,inputs)
    recipe_raw=read(args.recipes,inputs)
    same(identity(recipe_raw)['blob'],args.recipe_blob,'recipe bytes differ from Root-selected blob')
    recipe=decode(recipe_raw)
    fields(recipe,['schema','status','classification','system','task','normalization','source_inputs','primers',
                   'target','rendering','conditions','request_policy'],'recipe')
    same(recipe['schema'],'proposed-E05-supplied-context-body-packets/1','unknown recipe schema')
    fields(recipe['primers'],['surface','core'],'primer')
    fields(recipe['rendering'],['encoding','ordered_sections','part_framing','response_reminder'],'rendering')
    fields(recipe['request_policy'],['model','effort','client','sessions','limits','provider_argv_template',
                                     'settings','repair','readiness'],'request policy')
    same([recipe['request_policy']['model'],recipe['request_policy']['effort']],['claude-opus-5-5','max'],'unknown model profile')
    fields(recipe['source_inputs'],['case','case_packet','runtime_plan','surface_before','core_materialization',
                                   'core_before','provider','facts_oracle','focused_F_preparation'],'source input')
    same(recipe['source_inputs']['case'],CASE,'wrong task')
    same([r['id'] for r in recipe['conditions']],[r[0] for r in ORDER],'wrong four conditions/order')
    same([recipe['source_inputs']['surface_before'][k] for k in ('bytes','blob')],[1321,SURFACE_BLOB],'wrong Source recipe')
    same([recipe['source_inputs']['core_before'][k] for k in ('bytes','blob')],[1662,CORE_BLOB],'wrong Core recipe')
    same(recipe['source_inputs']['provider']['blob'],PROVIDER_BLOB,'wrong provider recipe')
    same(recipe['source_inputs']['core_materialization'],dict(git=CORE_GIT,path=CORE_INVENTORY),'wrong Core inventory pin')
    selection_raw=read(args.selection_dir/'selection.json',inputs); selection=decode(selection_raw)
    fields(selection,['status','files','source','provider','oracle_revision','every_oracle_fact_checked',
                      'historical_query_blob','historical_query_build_blob','captured_compiler_revision',
                      'limits','first_selection_attempt'],'selection')
    same([selection[k] for k in ('status','source','provider','oracle_revision','every_oracle_fact_checked',
                                'historical_query_blob','historical_query_build_blob','captured_compiler_revision')],
         ['Root-selected-audited-E05-before-F',SURFACE_BLOB,PROVIDER_BLOB,
          'b10c8283c99bcb169a96b2d6ada0830b2fb67a27',True,
          '720751b17e2af30bb204c480952f007eec9962aa','94f750fb6cdd88930206e962e282fb6b2fd83474',
          '79efa1e62c6565ee73287b276a642b760d650aec'],'wrong historical Root selection')
    offered={}
    for entry in selection['files']:
        fields(entry,['name','bytes','blob','sha256'],'audited file')
        need(entry['name'] in AUDITED and entry['name'] not in offered,'unknown/duplicate audited file')
        offered[entry['name']]=entry
    need(set(offered)==set(AUDITED),'incomplete audited inventory')
    selected={}
    for name,(size,blob,sha) in AUDITED.items():
        raw=read(args.selection_dir/name,inputs); actual=identity(raw)
        same(actual,dict(bytes=size,blob=blob,sha256=sha),'selected bytes differ: '+name)
        same(offered[name],dict(name=name,**actual),'selection inventory differs: '+name)
        selected[name]=raw
    surface=read(args.selection_dir/'surface-before.vive',inputs)
    provider=read(args.selection_dir/'provider.vive',inputs); core=read(args.core_before,inputs)
    same([identity(surface)['bytes'],identity(surface)['blob']],[1321,SURFACE_BLOB],'not exact Source before')
    same(identity(provider)['blob'],PROVIDER_BLOB,'not exact unchanged provider')
    same([identity(core)['bytes'],identity(core)['blob']],[1662,CORE_BLOB],'not exact Core before')
    # One fixed read-only Git operation binds the independent c353 inventory.
    # This materializer never invokes a language/tool/query/provider/model target.
    argv=['git','show',CORE_GIT+':'+CORE_INVENTORY]
    done=subprocess.run(argv,cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode==0 and done.stderr==b'','fixed Core inventory unavailable')
    inventory=decode(done.stdout)
    matches=[r for r in inventory['units'] if r['case']==CASE and r['kind']=='before']
    need(len(matches)==1,'duplicate/missing independent Core before entry')
    same([matches[0]['bytes'],matches[0]['blob']],[1662,CORE_BLOB],'Core inventory disagrees')
    need(selected['F.jsonl'].endswith(b'\n') and selected['F.jsonl'].count(b'\n')==1,'F must be one complete JSONL frame')
    facts=decode(selected['F.jsonl'])
    fields(facts,['core_admission','facts','public_basis','receipt','schema','status'],'F frame')
    same([facts['schema'],facts['status'],facts['public_basis'],facts['core_admission']],
         ['custody-focused/0','observation-only',False,'not-run'],'F overclaims authority')
    same(facts['receipt'],dict(algorithm='sha256',bytes=10440,digest=AUDITED['R.jsonl'][2]),'F/R binding differs')
    lines=surface.splitlines(keepends=True)
    need(len(lines)==53 and b''.join(lines[42:50])==SOURCE_IDLE,'Source53 idle anchors differ')
    source_focus=b''.join(lines[:42]+lines[50:])
    need(core.startswith(b'import provider.vive\n\n') and core.count(CORE_IDLE)==1,'fixed Core idle anchor differs')
    at=core.index(CORE_IDLE); core_focus=core[:at]+core[at+len(CORE_IDLE):]
    for header in CORE_HEADERS:
        need(core_focus.count(header)==1,'missing/duplicate retained Core procedure')
    need(core_focus.endswith(CORE_TAIL),'Core focus lost its trap/terminal tail')
    targets=recipe['target']; fields(targets,['surface','core'],'target')
    same(targets['surface']['selection'],dict(function_ordinal=5,name_span=[51,1,51,6],statement_ordinal=0,head_span=[52,3,52,9]),
         'changed original selection')
    same(facts['facts']['f'][1:],[5,[51,1,51,6],'relay'],'F selected wrong original function')
    same(facts['facts']['v']['site'],[0,[52,3,52,9],'return'],'F selected wrong original statement')
    for language,full in (('surface',surface),('core',core)):
        fields(targets[language],['header','before_body','selection','publication'] if language=='surface' else
               ['header','before_body','publication'],'language target')
        marker=(targets[language]['header']+(' ' if language=='surface' else '\n')+targets[language]['before_body']).encode()
        need(full.count(marker)==1,'target header/body not unique in exact before')
    # Unknown input selectors never become prompt material. Only these fixed
    # before/provider/F sources are reachable by any recipe part.
    part_order={
      'surface-full':['surface_before','provider'], 'core-full':['core_before','provider'],
      'core-focused':['core_before','provider'], 'surface-focused':['surface_before','provider','focused_F_preparation']}
    buffers={'system.txt':recipe['system'].encode(),'baselines/surface-before.vive':surface,
             'baselines/core-before.vive':core,'baselines/provider.vive':provider,'inputs/F.jsonl':selected['F.jsonl']}
    conditions=[]
    for order,(name,language,context) in enumerate(ORDER,1):
        row=recipe['conditions'][order-1]
        fields(row,['id','language','context','order','parts','facts'],'condition')
        same([row['language'],row['context'],row['order']],[language,context,order],'changed condition profile')
        same([part['input'] for part in row['parts']],part_order[name],'unknown/reordered prompt input')
        chunks=[f'Task ID: {CASE}\nCondition: {name}\nLanguage: {language}; context: {context}\n\n'.encode(),
                b'Task\n'+recipe['task'].encode()+b'\n\n',
                b'Response contract\n'+recipe['primers'][language].encode()+b'\n\n',
                block('Fixed target header',targets[language]['header'].encode()),
                block('Exact before body',targets[language]['before_body'].encode())]
        if context=='focused': chunks.append(b'\n'+FOCUS_NOTE.encode()+b'\n')
        if name=='surface-focused': chunks.append(SURFACE_SPAN_NOTE.encode()+b'\n')
        parts=[]
        for part in row['parts']:
            fields(part,['label','input','selection'],'prompt part'); key=part['input']
            need(type(part['label']) is str and type(part['selection']) is str,'nontext prompt selector')
            if key=='provider': content=provider; segments=None
            elif key=='focused_F_preparation':
                need(name=='surface-focused','F outside intended condition')
                chunks.append(b'\n'+FACT_NOTE.encode()+b'\n'); content=selected['F.jsonl']; segments=None
            elif key=='surface_before':
                content=surface if context=='full' else source_focus
                segments=[[0,len(surface)]] if context=='full' else [[0,len(b''.join(lines[:42]))],
                          [len(b''.join(lines[:50])),len(surface)]]
            elif key=='core_before':
                content=core if context=='full' else core_focus
                segments=[[0,len(core)]] if context=='full' else [[0,at],[at+len(CORE_IDLE),len(core)]]
            else: raise ValueError('unknown prompt input: '+key)
            if context=='full' or key=='provider': same(part['selection'],'all bytes','unknown full-byte selector')
            else: same(part['selection'],FOCUS_SELECTORS[(name,key)],'unknown focused selector')
            chunks.append(block(part['label'],content))
            parts.append(dict(label=part['label'],input=key,selection=part['selection'],
                              source_segments=segments,**identity(content)))
        chunks.append(b'\n'+recipe['rendering']['response_reminder'].encode()+b'\n')
        prompt=b''.join(chunks); filename=name+'.txt'; buffers[filename]=prompt
        conditions.append(dict(id=name,language=language,context=context,order=order,prompt=filename,
                               parts=parts,**identity(prompt)))
    # All source bytes/identities and inventory membership are checked before
    # the first output file. No partial packet is advertised as completed.
    need({p.name for p in args.selection_dir.iterdir()}==names,'selection membership changed')
    for path,(raw,physical) in inputs.items():
        current={}; need(read(path,current)==raw,'input bytes changed before emission')
        same(current[path][1],physical,'input identity changed before emission')
    def output_record(filename): return dict(file=filename,**identity(buffers[filename]))
    manifest=dict(schema='e05-supplied-context-packets/1',status='prepared-supplied-context-packets',
        model_requests=0,system=output_record('system.txt'),conditions=conditions,
        baselines=dict(surface=output_record('baselines/surface-before.vive'),
                       core=output_record('baselines/core-before.vive'),provider=output_record('baselines/provider.vive')),
        historical_F=dict(**output_record('inputs/F.jsonl'),authority='historical-observation-only'),
        argv_template=recipe['request_policy']['provider_argv_template'],
        settings={k:v for k,v in recipe['request_policy'].items() if k!='provider_argv_template'},
        provenance=dict(materializer=dict(path=str(script),**identity(script_raw)),
            recipes=dict(path=str(args.recipes),Root_selected_blob=args.recipe_blob,**identity(recipe_raw)),
            selection=dict(path=str(args.selection_dir/'selection.json'),record=selection,**identity(selection_raw)),
            core_inventory=dict(git=CORE_GIT,path=CORE_INVENTORY,argv=argv,**identity(done.stdout)),
            original_inputs=[dict(path=str(path),physical=physical,**identity(raw)) for path,(raw,physical) in inputs.items()]),
        limits=['Tools-disabled supplied context; not autonomous retrieval or model readiness.',
                'F is historical observation only; no current facts/edit/provider/query authority.',
                'No W/R/expected/after fixture content is supplied in user prompts.',
                'No provider usage, token ratio, static Core parity, runtime proof or minimum2x result.'])
    args.output.mkdir(mode=0o700)
    for filename,raw in buffers.items():
        destination=args.output/filename; destination.parent.mkdir(parents=True,exist_ok=True)
        with destination.open('xb') as stream: stream.write(raw)
        destination.chmod(0o640)
    with (args.output/'manifest.json').open('x',encoding='utf-8',newline='') as stream:
        stream.write(json.dumps(manifest,indent=2,allow_nan=False)+'\n')
    print(manifest['status'])
    return 0


if __name__=='__main__': raise SystemExit(main())
