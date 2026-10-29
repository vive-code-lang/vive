"""Independent ordered values, allocator attempts and releases for slice filling."""
maximum=2**64-1

def fold(h,x):
    return (h*33+x)&maximum

def model(case,word,denied):
    n,lo,hi,mode,halt=case
    attempts=0;events=[];items=[];visits=[];calls=clones=made=0
    def alloc():
        nonlocal attempts
        ident=attempts;attempts+=1
        return None if ident==denied else ident
    def settle(x):
        events.append(x)
    def setup_failure():
        for item in reversed(items):settle(item)
        return (False,0,attempts,events,[],0,0,0,0,[])
    if n and alloc() is None:return setup_failure()
    for i in range(n):
        id=0 if word else alloc()
        if id is None:return setup_failure()
        items.append((id,i&3))
    valid=lo<=hi<=n
    edge=11 if valid else 13
    if word:
        if valid:items[lo:hi]=[(0,mode)]*(hi-lo)
        h=edge
    elif mode==0:
        if valid:
            for pos in range(lo,hi):
                calls+=1
                if made==halt:
                    edge=17;break
                identity=alloc()
                if identity is None:
                    edge=17;break
                settle(items[pos]);items[pos]=(identity,32+made);made+=1
        h=fold(edge,made)
    else:
        seed_id=alloc()
        if seed_id is None:edge=17
        else:
            seed=(seed_id,19)
            if valid:
                for pos in range(lo,max(lo,hi-1)):
                    calls+=1;visits.append(items[pos][0])
                    if made==halt:
                        edge=17;break
                    if mode==1:items[pos]=(items[pos][0],19)
                    else:
                        identity=alloc()
                        if identity is None:
                            edge=17;break
                        clones+=1;settle(items[pos]);items[pos]=(identity,19)
                    made+=1
                if edge==11 and lo<hi:
                    settle(items[hi-1]);items[hi-1]=seed;seed=None
            if seed is not None:settle(seed)
        h=fold(edge,made)
    for x in reversed(items):
        h=fold(h,x[1])
        if not word:settle(x)
    return True,h,attempts,events,items,edge,made,calls,clones,visits

