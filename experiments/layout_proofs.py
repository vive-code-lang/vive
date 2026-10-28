"""Finite layout-family index proofs over mathematical integers.

These lemmas justify specific redundant index checks only. They are not a
verification of the compiler, FFI pointers, memory model, or whole program.
"""
import hashlib
import time
from pathlib import Path


def prove_layouts(layouts):
    started=time.perf_counter()
    try:
        import z3
    except ImportError:
        raise RuntimeError('This experiment requires .venv/bin/pip install -r requirements/research.txt')
    maximum=(1<<64)-1
    results=[]
    for layout in layouts:
        stride,offset=layout['record_bytes'],layout['field_offset']
        assert stride>=8 and 0<=offset and offset+8<=stride
        row,rows=z3.Ints('row rows')
        assumptions=[row>=0,rows>=0,row<rows,rows*stride<=maximum]
        solver=z3.Solver();solver.set(timeout=5000);solver.add(*assumptions)
        assert solver.check()==z3.sat, 'Non-vacuity check failed'
        obligations={'increment_fits':(row+1)*stride>maximum,
                     'increment_within_len':(row+1)*stride>rows*stride,
                     'field_end_within_len':row*stride+offset+8>rows*stride}
        for name,violation in obligations.items():
            solver.push();solver.add(violation)
            query=solver.to_smt2();answer=solver.check();assert answer==z3.unsat,(layout,name,str(answer))
            results.append(dict(layout=layout['id'],obligation=name,result=str(answer),smt2=query))
            solver.pop()
    # Demonstrate why an arbitrary loop without the alignment invariant is unsafe.
    at,length=z3.Ints('at length');solver=z3.Solver()
    solver.add(at>=0,at<length,length<=maximum,at+16>maximum)
    assert solver.check()==z3.sat
    missing_invariant_counterexample={str(k):str(solver.model()[k]) for k in solver.model()}
    # Arbitrary document values do not justify removing checked total addition.
    total,value=z3.Ints('total value');solver=z3.Solver()
    solver.add(total==(1<<63)-1,value==1,total+value>(1<<63)-1)
    assert solver.check()==z3.sat
    return dict(solver='Z3 '+z3.get_version_string(),integer_model='unbounded Int; explicit uint64 bounds',
                solver_wall_seconds=time.perf_counter()-started,
                layouts=len(layouts),proved_obligations=len(results),non_vacuous=True,results=results,
                missing_alignment_counterexample=missing_invariant_counterexample,
                signed_sum_overflow_possible=True,checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                assumptions=['len is a stride multiple; rows=len/stride; row indexes are aligned',
                             'descriptor field fits one record; descriptors and kind dispatch are validated',
                             'data points to the actual len-byte allocation and out is an aligned writable i64 pointer'],
                limitations=['Not an end-to-end compiler proof','No proof of pointer provenance, allocator behavior, concurrency or external caller honesty'])
