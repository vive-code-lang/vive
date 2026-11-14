"""Monomorphic numeric-domain inference and checked lowering for the research frontend."""
import hashlib
import json
from compiler import Diagnostic, Program, BUILTINS

MINIMUM=-(1<<63)
MAXIMUM=(1<<63)-1


class Variable:
    def __init__(self,label=None,numeric=False,hint='value'):
        self.parent=self
        self.rank=0
        self.label=label
        self.numeric=numeric
        self.hint=hint

    def root(self):
        if self.parent is not self:self.parent=self.parent.root()
        return self.parent


def unify(a,b):
    a,b=a.root(),b.root()
    if a is b:return a
    if a.label and b.label and a.label!=b.label:
        code='E0303' if a.label not in ('bool','i64') and b.label not in ('bool','i64') else 'E0102'
        raise Diagnostic(code,f'Incompatible contracts {a.label} and {b.label}; use an explicit domain conversion')
    label=a.label or b.label
    if label=='bool' and (a.numeric or b.numeric):raise Diagnostic('E0102','Expected a numeric domain, found bool')
    if a.rank<b.rank:a,b=b,a
    b.parent=a
    if a.rank==b.rank:a.rank+=1
    a.label=label;a.numeric=a.numeric or b.numeric
    return a


def infer_and_lower(source):
    domains=source.domains
    functions={}
    variables=[]
    node_types={}
    literal_checks={}
    locals_by_function={}
    wrapping=[]
    conversions=[]

    def variable(label=None,numeric=False,hint='value'):
        if len(variables)>=50000:raise Diagnostic('E0310','Numeric inference budget exceeded (50,000 variables)')
        result=Variable(label,numeric or (label is not None and label!='bool'),hint)
        variables.append(result);return result

    for f in source:
        name=f['name']
        if name in functions or name in domains or name in BUILTINS:raise Diagnostic('E0104',f'Duplicate or reserved function {name}')
        if f.get('public') and (f['result'] is None or any(t is None for _,t in f['params'])):
            raise Diagnostic('E0301',f'Public function {name} requires explicit parameter and result contracts')
        functions[name]=dict(source=f,params=[variable(t,hint=f'{name}.{n}') for n,t in f['params']],result=variable(f['result'],hint=f'{name} result'))

    def expression(node,env,relaxed_literal=False):
        kind=node[0]
        if kind=='int':
            v=variable(numeric=True,hint=f'integer literal {node[1]}')
            literal_checks[id(node)]=(node[1],v,not relaxed_literal)
        elif kind=='bool':v=variable('bool')
        elif kind=='name':
            if node[1] not in env:raise Diagnostic('E0101',f'Unknown binding {node[1]}')
            v=env[node[1]][0]
        elif kind=='call':
            name,args=node[1],node[2]
            if name in domains:
                if len(args)!=1:raise Diagnostic('E0106',f'{name} conversion requires one argument')
                argument=expression(args[0],env)
                unify(argument,variable(numeric=True))
                v=variable(name)
                conversions.append((argument,v))
                if args[0][0]=='int' and not domains[name][0]<=args[0][1]<=domains[name][1]:
                    raise Diagnostic('E0304',f'Constant {args[0][1]} is outside {name}')
            elif name=='wrapping_add':
                if len(args)!=2:raise Diagnostic('E0106','wrapping_add requires two arguments')
                v=variable(numeric=True)
                for arg in args:unify(v,expression(arg,env,relaxed_literal=True))
                wrapping.append(v)
            else:
                if name not in functions:raise Diagnostic('E0101',f'Unknown function {name}')
                target=functions[name]
                if len(args)!=len(target['params']):raise Diagnostic('E0106',f'Wrong argument count for {name}')
                for arg,expected in zip(args,target['params']):unify(expression(arg,env),expected)
                v=target['result']
        elif kind=='unary':
            operand=expression(node[2],env,relaxed_literal=True)
            if node[1]=='!':unify(operand,variable('bool'));v=variable('bool')
            else:unify(operand,variable(numeric=True));v=operand
        else:
            operator=node[1]
            left=expression(node[2],env,relaxed_literal=True)
            right=expression(node[3],env,relaxed_literal=True)
            joined=unify(left,right)
            if operator in ('&&','||'):unify(joined,variable('bool'));v=variable('bool')
            elif operator in ('==','!='):v=variable('bool')
            elif operator in ('<','<=','>','>='):
                unify(joined,variable(numeric=True));v=variable('bool')
            else:unify(joined,variable(numeric=True));v=joined
        node_types[id(node)]=v
        return v

    def block(statements,env,result,locals_):
        bindings=[]
        for s in statements:
            kind=s[0]
            if kind=='bind':
                _,name,mutable,annotation,value=s
                if name in env:raise Diagnostic('E0104',f'Duplicate or shadowed binding {name}')
                inferred=expression(value,env)
                if annotation:unify(inferred,variable(annotation))
                env[name]=(inferred,mutable);locals_.append((name,inferred));bindings.append(name)
            elif kind=='assign':
                if s[1] not in env:raise Diagnostic('E0101',f'Unknown binding {s[1]}')
                target,mutable=env[s[1]]
                if not mutable:raise Diagnostic('E0103',f'Cannot assign immutable binding {s[1]}')
                unify(target,expression(s[2],env))
            elif kind=='return':unify(result,expression(s[1],env))
            elif kind in ('if','while'):
                unify(expression(s[1],env),variable('bool'))
                block(s[2],env,result,locals_)
                if kind=='if':block(s[3],env,result,locals_)
            else:expression(s[1],env)
        for name in bindings:del env[name]

    for name,entry in functions.items():
        env={};f=entry['source'];locals_=[]
        for (parameter,_),v in zip(f['params'],entry['params']):
            if parameter in env:raise Diagnostic('E0104',f'Duplicate parameter {parameter}')
            env[parameter]=(v,False)
        block(f['body'],env,entry['result'],locals_)
        locals_by_function[name]=locals_
    # Resolve conversion inputs after every call/body constraint is present.
    # A known source domain stays distinct. An otherwise unbound source gets
    # its sole contextual domain; conflicting contexts require an annotation.
    contexts={}
    for argument,target in conversions:
        root=argument.root()
        if root.label is None:contexts.setdefault(root,[]).append(target)
    for argument,targets in contexts.items():
        labels={target.root().label for target in targets}
        if len(labels)!=1:raise Diagnostic('E0302','Conversion input has multiple inferred domain contexts; annotate the private value or helper')
        unify(argument,targets[0])
    for v in variables:
        if v.root().label is None:raise Diagnostic('E0302',f'Cannot infer a closed contract for {v.hint}; add a domain annotation')
    for value,v,strict in literal_checks.values():
        label=v.root().label
        if strict and label in domains and not domains[label][0]<=value<=domains[label][1]:
            raise Diagnostic('E0304',f'Constant {value} is outside {label} {domains[label]}')
    for v in wrapping:
        label=v.root().label
        if label!='i64' and domains.get(label)!=(MINIMUM,MAXIMUM):
            raise Diagnostic('E0308','wrapping_add requires the full signed 64-bit transport domain in this milestone')

    guards={};guard_functions=[]
    for i,(name,(low,high)) in enumerate(domains.items()):
        helper=f'vive_domain_guard_{i}'
        while helper in functions or helper in domains:helper+='x'
        guards[name]=helper
        condition=('binary','||',('binary','<',('name','value'),('int',low)),('binary','>',('name','value'),('int',high)))
        guard_functions.append(dict(name=helper,params=[('value','i64')],result='i64',internal=True,
                                    body=[('if',condition,[('return',('binary','/',('int',1),('int',0)))],[]),('return',('name','value'))]))

    def guard(value,label):return ('call',guards[label],[value]) if label in guards else value

    def lower_expression(node):
        kind=node[0];label=node_types[id(node)].root().label
        if kind in ('int','bool','name'):return node
        if kind=='call':
            args=[lower_expression(a) for a in node[2]]
            return ('call',guards[node[1]],args) if node[1] in domains else ('call',node[1],args)
        if kind=='unary':
            value=('unary',node[1],lower_expression(node[2]))
            return guard(value,label) if node[1]=='-' else value
        value=('binary',node[1],lower_expression(node[2]),lower_expression(node[3]))
        return guard(value,label) if node[1] in ('+','-','*','/','%') else value

    def lower_block(statements,env,result):
        lowered=[]
        bindings=[]
        for s in statements:
            k=s[0]
            if k=='bind':
                label=node_types[id(s[4])].root().label;env[s[1]]=label;bindings.append(s[1])
                lowered.append(('bind',s[1],s[2],'bool' if label=='bool' else 'i64',guard(lower_expression(s[4]),label)))
            elif k=='assign':lowered.append(('assign',s[1],guard(lower_expression(s[2]),env[s[1]])))
            elif k=='return':lowered.append(('return',guard(lower_expression(s[1]),result)))
            elif k=='if':lowered.append(('if',lower_expression(s[1]),lower_block(s[2],env,result),lower_block(s[3],env,result)))
            elif k=='while':lowered.append(('while',lower_expression(s[1]),lower_block(s[2],env,result)))
            else:lowered.append(('expr',lower_expression(s[1])))
        for name in bindings:del env[name]
        return lowered

    lowered=Program(guard_functions)
    contracts=[]
    for name,entry in functions.items():
        f=entry['source'];params=[v.root().label for v in entry['params']];result=entry['result'].root().label
        env={n:t for (n,_),t in zip(f['params'],params)}
        body=[('expr',guard(('name',n),t)) for n,t in env.items() if t in guards]
        body+=lower_block(f['body'],env,result)
        lowered.append(dict(name=name,public=f.get('public',False),params=[(n,'bool' if t=='bool' else 'i64') for (n,_),t in zip(f['params'],params)],
                            result='bool' if result=='bool' else 'i64',body=body,parameter_contracts=params))
        contracts.append(dict(name=name,public=f.get('public',False),parameters=[dict(name=n,contract=t,inferred=declared is None) for (n,declared),t in zip(f['params'],params)],
                              result=result,result_inferred=f['result'] is None,locals=[dict(name=n,contract=v.root().label) for n,v in locals_by_function[name]]))
    public_functions=sorted([{k:v for k,v in f.items() if k not in ('locals','result_inferred')} for f in contracts if f['public']],key=lambda f:f['name'])
    public_names={p['contract'] for f in public_functions for p in f['parameters']}|{f['result'] for f in public_functions}
    interface=dict(version=1,functions=public_functions,domains={k:list(v) for k,v in sorted(domains.items()) if k in public_names},abi='signed-64 numeric transport; boolean _Bool',overflow='checked in every profile')
    fingerprint=hashlib.sha256(json.dumps(interface,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    lowered.manifest=dict(version=1,scope='monomorphic numeric-domain research subset',domains={k:list(v) for k,v in sorted(domains.items())},functions=contracts,
                          public_interface=interface,interface_fingerprint=fingerprint,inference_variables=len(variables),
                          limitations=['Signed 64-bit transport only; no automatic narrow storage or bigint fallback','No rank-1 polymorphism, branch range proofs, effects or resource inference'])
    lowered.source_domains=domains
    lowered.public_exports=[f['name'] for f in contracts if f['public']]
    return lowered
