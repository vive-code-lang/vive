"""Prepared-context leaf; no CLI, setup, compiler import or automatic build.

The committed driver prepares and admits c and n. This module contains
only the66 new target actors, not the historical809/157/58 prerequisites.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import stat

HERE='surface/tests/pattern-scope-composition/'
MODULE='5c6b893e8217dda47f6801d27087bd383c5ee65f'
TOOLS='e149619ea37cfc6aa6833f9e36c02904714ff57c'
NORMAL='7c1d1be3e7996fb9ebea55b6db1873443bb6e89f'


def need(v,m):
    if not v:raise ValueError(m)


def same(a,b,m):
    need(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),m)


def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


class ProviderView:
    """Trusted internal binding of existing Replay methods to one actual provider."""
    def __init__(self,c,p):self.c=c;self.providers={'reader':p};self.reader=p['root']
    def __getattr__(self,name):return getattr(self.c,name)


def frozen(c,pin,path):
    text=c.r.bind(pin,path)
    c.keep(c.r.out/'inputs'/pin/path,text,'independent-followthrough-input')
    return text


def rows(c,packet,edited=False):
    result=[]
    offered_rows=packet['behavior_literals'] if edited else packet['cases']
    for item in offered_rows:
        row=dict(id=item['id'],inputs=deepcopy(item['inputs']),provider_kind='reader',
            provider={**packet['provider']['controls'],**item['control_changes']},
            result=deepcopy(item['after'] if edited else item['result']),events=deepcopy(item['events']),
            custody=dict(zip(packet['custody_order'],item['custody'])))
        actual=c.r.h['codec'].native_literal(row,'result')
        if edited:
            same(actual['words'],item['after_Report_words'],'independent edited REPORT codec')
            same(actual['outputs_before'],item['outputs_before'],'independent edited sentinels')
            same(actual['outputs_after'],item['after_outputs_after'],'independent edited publication')
            same(actual['physical'],packet['physical_literal'],'independent edited FILE/token obligations')
        else:
            same(actual,item['native'],'independent complete module native literal')
            same(c.r.h['codec'].reference_literal(row,'result'),item['Reference'],'independent module Reference codec')
        result.append(row)
    need(len(result)==(3 if edited else 2),'wrong frozen row count');return result


def exercise(c,view,label,core,provider,directory,literals,cfile,modes):
    unit=dict(id=label,rows=deepcopy(literals));r=c.r
    for i,row in enumerate(literals,1):
        type(c).reference(view,unit,row,i,core,provider,directory)
    for mode,flags in modes.items():
        binary=directory/('native-'+mode)
        argv=[r.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration',
            '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1',
            '-I',c.root/'core/runtime',cfile,c.transport,c.observer,'-o',binary]
        same(c.success(c.run(label+'-'+mode+'-build',argv,binary=binary,timeout=300)),'','compiler stdout');c.valid()
        elf=r.h['focus'].elf(binary);r.data['followthrough_ELFs'].append(elf);r.save()
        for i,row in enumerate(literals,1):
            value=c.rt.decode(c.success(c.run(label+'-'+mode+'-'+str(i),
                [binary,*r.h['codec'].native_arguments(row)],binary=binary,native=True,timeout=30)))
            r.h['codec'].check_native(value,row,'result')
            same({k:value[k] for k in row['custody']},row['custody'],'close-once/custody literal')
            r.data['observations'].append(dict(backend='native',unit=label,mode=mode,history=row['id'],actual=value));c.valid()
        same(r.h['focus'].elf(binary),elf,'owned native bytes changed');r.retire(binary,c.stage)


def run_prepared(c,n,handoff):
    """Root-only call AFTER exact current-build,809,157 and58 receipt admission.

    c: current Replay-compatible recording context (NOT Optimized.run); n: Root's
    fully audited normal reader facade, exposing audit.units, normal_read(label),
    original_path(label). No offered status or candidate-supplied callback is used
    as approval. Caller owns first-failure/final-tool checks and outer cleanup.
    """
    r=c.r;start=len(r.data['commands']);observations=len(r.data['observations']);owned=len(r.owned)
    need(not r.data.get('followthrough_ELFs'),'fresh receiver required')
    need(c.root.is_absolute() and c.root.resolve()==c.root,'explicit repository root')
    r.data.update(status='running-module-and-edited-followthrough',followthrough_ELFs=[],
        followthrough_limits='Separate source-informed module values and informed edited Ok9. No change to original20/809; '
            'helper-call obligations are not observer fields; no new malformed-payload/host/sanitizer/static-parity claim.')
    m=json.loads(frozen(c,MODULE,HERE+'module-values/cases.json'))
    t=json.loads(frozen(c,TOOLS,HERE+'normal-tools/cases.json'))
    after=frozen(c,TOOLS,HERE+'normal-tools/after.vive').encode()
    module_rows=rows(c,m);edited_rows=rows(c,t,True)
    p=c.providers['reader'];view=ProviderView(c,p)
    # Reused C is valid only with unchanged complete runtime/header source.
    same(r.git('rev-parse',r.args.source_revision+':core/runtime').strip(),
         r.git('rev-parse',NORMAL+':core/runtime').strip(),'retained C runtime source differs')
    for style in ('inline','shared'):
        matches=[u for u in n.audit.units if u['source']=='sources/modules/entry.vive' and u['style']==style and
                 u['entry']=='run' and u['policy']=='replace' and u['treatment']=='candidate']
        need(len(matches)==1,'missing/ambiguous independently audited C09 product');old=matches[0]
        directory=r.out/('module-'+style);directory.mkdir();core=directory/'client.vive'
        old_text=n.normal_read(old['core']).decode();old_provider=n.audit.providers['reader']['root']
        text,changes=c.rt.project_imports(old_text,n.original_path(old['core']),str(core),
            n.original_path(old_provider),str(p['root']))
        c.keep(core,text,'reused-normal-C09-import-only-Core')
        c.keep(directory/'projection.json',json.dumps(changes,sort_keys=True)+'\n','reversible-normal-product-relocation')
        label='module-'+style;c.check(core,label+'-Core-check')
        snap=c.snapshot(core,label+'-snapshot',[(core,text),*p['closure']])
        type(c).validate_product(view,snap,'reader',1,style);c.valid()
        generated=n.normal_read(old['core'].removesuffix('/client.vive')+'/generated.c').decode()
        r.h['codec'].check_c_abi(generated,1)
        cfile=c.keep(directory/'generated.c',generated,'exact-qualified-normal-C09-C-export')
        exercise(c,view,label,core,p,directory,module_rows,cfile,{'O0':['-O0'],'O2':['-O2']})
    # Handoff came from the actual compiled-engine58-actor transaction, not a
    # newly copied fixture passed off as an edit. Root has pinned/recounted it.
    same([handoff[k] for k in ('schema','status','engine','contract_git','runtime_executed')],
         ['pattern-scope-edited-tool-handoff/1','verified-tools-runtime-not-run','compiled',TOOLS,False],'edited handoff contract')
    source=Path(handoff['source']['path']);provider=Path(handoff['provider']['path'])
    for path,offered in ((source,handoff['source']),(provider,handoff['provider'])):
        s=path.lstat();need(path.resolve()==path and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o640,
                           'actual edited handoff must remain canonical0640')
        ident=[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]
        same(ident,offered['identity'],'edited/provider snapshot stale');same(blob(path.read_bytes()),offered['blob'],'handoff bytes stale')
        r.identities[path]=ident  # regular() requires0644, so never misuse protected for these0640 files.
    need(source.read_bytes()==after,'actual edited path not exact frozen after Source')
    need(provider.read_bytes()==p['root'].read_bytes(),'edited declaring Reader differs')
    same([handoff['Source_blob'],handoff['provider_blob']],[blob(after),blob(provider.read_bytes())],'handoff top-level byte claims')
    same(handoff['behavior_literals'],t['behavior_literals'],'offered literals are not independent authority')
    ep=dict(root=provider,closure=[(provider,provider.read_text())],interface=p['interface'])
    c.check(provider,'edited-provider-check')
    snap=c.snapshot(provider,'edited-provider-snapshot',ep['closure']);same(snap['interface'],p['interface'],'actual edited provider full metadata');c.valid()
    ep['snapshot']=r.out/'snapshots/edited-provider-snapshot.json';ev=ProviderView(c,ep)
    checked=c.rt.decode(c.success(type(c).source(ev,'check',source,'reader','edited-Source-check')))
    same(checked,dict(t['flow']['check_literal'],ownership_validated=True,experimental_word_outcomes=False),
         'complete ordinary edited Source/custody check');c.valid()
    api=c.rt.decode(c.success(type(c).source(ev,'api',source,'reader','edited-API',entry='via_plain')))
    expected=deepcopy(t['api']['selected_without_fingerprint'])
    expected['fingerprint']=hashlib.sha256(json.dumps(expected,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    same(api,expected,'actual edited API');c.valid()
    for style in ('inline','shared'):
        label='edited-'+style;directory=r.out/label;directory.mkdir();core=directory/'client.vive'
        emitted=c.rt.decode(c.success(type(c).source(ev,'emit',source,'reader',label+'-emit',entry='via_plain',style=style,output=core)))
        same(emitted,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'actual edited emission mode');c.valid()
        r.retain(core,role='fresh-actual-edited-Core');r.retain(core.with_suffix('.map.json'),role='actual-edited-map')
        c.check(core,label+'-Core-check');snap=c.snapshot(core,label+'-snapshot',[(core,core.read_text()),*ep['closure']])
        type(c).validate_product(ev,snap,'reader',1,style);c.valid()
        generated=c.success(c.run(label+'-export',[c.root/'core/.lake/build/bin/nativeC','export',core,
            'surface_export','vive_r2_entry','--trust-foreign-module',provider]))
        r.h['codec'].check_c_abi(generated,1);c.valid()
        cfile=c.keep(directory/'generated.c',generated,'fresh-actual-edited-Result2-C-export')
        exercise(c,ev,label,core,ep,directory,edited_rows,cfile,{'O2':['-O2']})
    same(len(r.data['commands'])-start,66,'bounded followthrough actor count')
    new=r.data['observations'][observations:]
    same([sum(x['backend']==k for x in new) for k in ('Reference','native')],[10,14],'followthrough observations')
    same(len(r.owned)-owned,6,'followthrough builds');need(all(b in r.retired for b in r.owned[owned:]),'owned output not retired')
    need(source.read_bytes()==after and provider.read_bytes()==ep['closure'][0][1].encode(),'edited pair changed')
    r.data['followthrough_result']=dict(status='completed-finite-module-and-edited-followthrough',target_actors=66,
        module=dict(Reference=4,native=8,retirements=4),edited=dict(Reference=6,native=6,retirements=2))
    r.save();return r.data['followthrough_result']
