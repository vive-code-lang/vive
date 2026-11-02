from pathlib import Path


def check_grid(raw: Path):
    roots=[[i for i in range(3) if mask>>i&1] for mask in range(8)]+[[2,1,0],[1,0,1]]
    outcomes={}
    count=0
    with raw.open() as rows:
        for mask in range(512):
            graph=[]
            for i in range(3):
                xs=[j for j in range(3) if mask>>(3*i+j)&1]
                graph.append((xs[:1] if i%2==0 else [])+xs)
            for pos,starts in enumerate(roots):
                reachable=set(starts)
                for _ in range(3):
                    reachable |= {child for i in reachable for child in graph[i]}
                for refused in range(4):
                    discovered=[]
                    def visit(i):
                        if i in discovered:
                            return
                        discovered.append(i)
                        if i==refused:
                            raise ValueError(i)
                        for child in graph[i]:
                            visit(child)
                    try:
                        for i in starts:
                            visit(i)
                        assert set(discovered)==reachable
                        status="O"+",".join(map(str,discovered))
                    except ValueError as error:
                        assert refused in reachable
                        status="E"+str(error.args[0])
                    actual=rows.readline().rstrip("\n")
                    assert actual==f"{mask} {pos} {refused} {status}",(actual,mask,pos,refused,status)
                    count+=1
                    key="accepted" if status.startswith("O") else "refused"
                    outcomes[key]=outcomes.get(key,0)+1
        assert not rows.read()
    report=dict(rows=count,**outcomes)
    return report
