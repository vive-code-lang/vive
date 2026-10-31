"""Private typed same-tail experiment for the standalone loop-scope probe.

This only redirects an identical consuming close/return to the final tail of
that loop's own enclosing block. The caller must recheck all ordinary typing
and custody after expansion. Unknown shapes remain unchanged.
"""
from dataclasses import replace

from .frontend import Node


def share(checked, marked, tokens):
    origins=[]
    positions={(t.source,t.line,t.column):i for i,t in enumerate(tokens)}

    def expression(node):
        kind=node.type.root().name
        if node.kind not in ('name','int','bool','not','binary','convert','result','call') or kind is None or checked.owns(kind):
            return None
        children=[]
        for child in node.children:
            if not isinstance(child,Node):return None
            key=expression(child)
            if key is None:return None
            children.append(key)
        return (node.kind,kind,node.value,node.constructor,
            node.binding if node.kind=='name' else None,tuple(children))

    def terminal(nodes):
        if len(nodes)<2:return None
        bind,returned=nodes[-2:]
        if bind.kind!='bind' or returned.kind!='return':return None
        value=bind.children[0]
        if value.kind!='propagate' or len(value.children)!=1:return None
        call=value.children[0]
        if call.kind!='call' or len(call.children)!=1:return None
        argument=call.children[0]
        if argument.kind!='name' or argument.binding not in marked:return None
        if call.value!=marked[argument.binding][1].text:return None
        result=returned.children[0]
        key=expression(result)
        if key is None:return None
        # Only an unused close-result binder may differ between the tails.
        pending=[result]
        while pending:
            node=pending.pop()
            if node.kind=='name' and node.binding is bind.binding:return None
            pending.extend(node.children)
        return argument.binding,call.value,bind.binding.type.root().name,key

    def span(node):
        token=node.token;start=positions[(token.source,token.line,token.column)]
        end=next(t for t in tokens[start:] if t.text==';')
        return dict(source=token.source,start=dict(line=token.line,column=token.column),
            end=dict(line=end.line,column=end.column+1))

    def branches(node):
        if node.kind=='if':return node.children[1:]
        if node.kind in ('match','owner_match','transition_match'):return [a.children for a in node.value]
        return []

    def redirect(nodes,target,tail,loop):
        if terminal(nodes)==target:
            original=nodes[-2:]
            nodes[-2:]=[Node('break',replace(original[0].token,text='break'))]
            origins.append(dict(replacement='break',original_tail=[span(n) for n in original],
                shared_tail=[span(n) for n in tail],
                loop=dict(source=loop.token.source,line=loop.token.line,column=loop.token.column)))
        for node in nodes:
            # A break under a nested while would exit the wrong loop.
            for branch in branches(node):redirect(branch,target,tail,loop)

    def statements(nodes):
        for node in nodes:
            for branch in branches(node):statements(branch)
            if node.kind=='while':statements(node.children[1])
        if len(nodes)>=3 and nodes[-3].kind=='while':
            target=terminal(nodes)
            if target is not None:redirect(nodes[-3].children[1],target,nodes[-2:],nodes[-3])

    for function in checked.functions.values():
        if function.body is not None:statements(function.body)
    return dict(experimental=True,rewrites=len(origins),origins=origins)
