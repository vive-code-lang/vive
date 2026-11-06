"""Preregistered existing histories; no compiler, evaluator or process imports."""
CORE_BUILD = '05ad2fed8e279e9b926bccc8fe9a81570b0bee60'
CORE_TREE = '75887cfbc08c3e317a45636e55c1718166479680'
TARGETS = ['Vive','vive','nativeC','nativeRust','nativeOwn','declarations','packageCore']
SELECTED = [
    'R06-work-err0-close-err9', 'R08-work-err7-close-err0',
    'R11-zero-trip-skips-body-trap', 'R12-continue-advances-once',
    'R14-consuming-return-bypasses-latch', 'R31-retained-worker-error-close0',
    'L02-renamed-lease-primary0-release9', 'A02-retained-worker-trap-before-read',
    'A04-local-mutation-preserves-captured-count',
]
COUNTS = dict(version=2, **{'Source-check':10}, api=10, emit=20, admit=58, snapshot=58,
    Reference=28, **{'grant-denial':60}, export=20, build=60, native=108)
COVERAGE = dict(commands=434,actor_counts=COUNTS,selected_histories=9,
    selected_original_Reader=6,selected_original_Lease=1,selected_additive=2,
    Reference=36,native=108,exports=20,C_builds=60,retirements=60,grant_refusals=60,
    Reference_batches=28,value_input_products=48)


def require(value,message):
    if not value: raise ValueError(message)


def selected_rows(rows):
    require(len(rows)==39 and len({r['id'] for r in rows})==39,'missing original frozen39 inventory')
    offered={r['id']:r for r in rows}
    require(set(SELECTED)<=set(offered),'missing selected frozen history')
    chosen=[offered[name] for name in SELECTED]
    require(sorted({len(r['inputs']) for r in chosen})==[1,2,3],'missing callable input width')
    require(sum(r['cohort']=='original34' and r['provider_kind']=='reader' for r in chosen)==6 and
        sum(r['provider_kind']=='lease' for r in chosen)==1 and
        sum(r['cohort']=='additive5' for r in chosen)==2,'changed selected cohort classification')
    return chosen


def build_provenance(data):
    require(type(data) is dict and data.get('status')=='built-current-integrated-Core' and
        data.get('source_revision')==CORE_BUILD and data.get('actual_core_tools_built_from')==CORE_BUILD and
        data.get('core_tree')==CORE_TREE and data.get('failures')==[] and data.get('targets')==TARGETS,
        'completed exact seven-target package-Core build required')
    rows=data.get('commands',[])
    require(len(rows)==7 and [r.get('target') for r in rows]==TARGETS and all(
        r.get('outcome')=='completed' and type(r.get('returncode')) is int and r['returncode']==0 and
        r['argv'][-2:]==['build',r['target']] for r in rows),'incomplete seven-target Core build actors')


def callable_metadata(interface,arity,style):
    require(style in ('inline','shared'),'unknown requested emitter')
    found=[p for p in interface['procedures'] if p['name']=='surface_export']
    require(len(found)==1 and len(found[0]['formals'])==arity+2,'wrong selected public formal width')
    fields=found[0]['formals']; marks=[f.get('valueInput') for f in fields]
    require(all(mark is True for mark in marks[:arity]) if style=='inline' else
        all(mark is None or mark is False for mark in marks[:arity]),'changed style-specific value-input metadata')
    require(all(mark is None or mark is False for mark in marks[arity:]),'fresh output marked val')
    return dict(style=style,input_words=arity,output_words=2,valueInput=marks)


def plan(r,latch):
    """Public runtime_plan.build argv, bounded to selected9 and explicit counts."""
    root=r.root; core=root/'core/.lake/build/bin'; specs=[]
    def add(label,kind,argv,**facts):
        specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    def snapshot(label,path,subject,**facts):
        add(label+'-check','admit',[core/'vive','check',path],**facts)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),subject=subject,**facts)
    def options(kind): return ['--core-library',r.providers[kind],'--lake',r.tools['lake'],'--core-query','compiled']
    surface=[r.tools['python'],root/'surface/vive']
    add('cc-version','version',[r.tools['cc'],'--version'])
    add('lean-version','version',[r.tools['lake'],'env','lean','--version'],cwd=str(root/'core'))
    for kind,provider in r.providers.items(): snapshot(kind+'-before',provider,'provider',provider=kind)
    for source in r.sources:
        common=[source['path'],*options(source['provider'])]
        add(source['id']+'-Source-check','Source-check',[*surface,'check',*common],source=source['id'])
        add(source['id']+'-API','api',[*surface,'api',*common],source=source['id'])
    for script in r.scripts.values(): snapshot(script['id'],script['path'],'script',script=script['id'],provider=script['kind'])
    for unit in r.units:
        ident=unit['id']; directory=unit['directory']; source=unit['source']
        add(ident+'-emit','emit',[*surface,'emit-core-export',source['path'],'--entry',unit['entry'],
            '--calls',unit['style'],'--export-name','surface_export','--output',unit['core'],'--map',directory/'source-map.json',
            *options(source['provider'])],unit=ident)
        snapshot(ident,unit['core'],'client',unit=ident)
        for group in unit['groups']:
            label=ident+'-'+group['script']['id']
            snapshot(label,group['path'],'projection',unit=ident,group=group['script']['id'],project=True)
            add(label+'-Reference','Reference',[r.tools['lake'],'env','lean','--run',root/latch.REFERENCE,
                group['path'],'surface_export',*(','.join(map(str,row['inputs'])) for row in group['rows'])],
                cwd=str(root/'core'),unit=ident,group=group['script']['id'])
        export=[core/'nativeC','export',unit['core'],'surface_export','vive_r2_entry']
        for category,granted in [('missing',None),('Surface-path',source['path']),('generated-Core',unit['core'])]:
            add(ident+'-'+category+'-denied','grant-denial',[*export,*(['--trust-foreign-module',granted] if granted else [])],unit=ident,category=category)
        add(ident+'-export','export',[*export,'--trust-foreign-module',r.providers[source['provider']]],unit=ident)
        for mode,flags in latch.MODES.items():
            binary=directory/(mode+'.bin')
            add(ident+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,
                '-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT',
                '-DVIVE_R2_INPUT_WORDS='+str(unit['arity']),'-I',root/'core/runtime',directory/'generated.c',r.transport,r.observer,'-o',binary],
                unit=ident,binary=str(binary))
            for index,row in enumerate(unit['rows']):
                add(ident+'-'+mode+'-'+row['id'],'native',[binary,*r.codec.native_arguments(row)],
                    unit=ident,case=row['id'],mode=mode,binary=str(binary),retire=index==len(unit['rows'])-1)
    for kind,provider in r.providers.items(): snapshot(kind+'-after',provider,'provider',provider=kind)
    counts={kind:sum(s['kind']==kind for s in specs) for kind in {s['kind'] for s in specs}}
    require(counts==COUNTS and len(specs)==434 and len({s['label'] for s in specs})==434,'changed selected9 actor plan')
    return specs
