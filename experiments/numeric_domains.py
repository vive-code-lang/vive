"""Small executable range/layout probe; not a new Vive frontend or performance result."""
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class Domain:
    low: int
    high: int

    def __post_init__(self):
        if self.low > self.high:raise ValueError('empty domain')

    def add(self,other):return Domain(self.low+other.low,self.high+other.high)
    def sub(self,other):return Domain(self.low-other.high,self.high-other.low)
    def mul(self,other):
        products=[a*b for a in (self.low,self.high) for b in (other.low,other.high)]
        return Domain(min(products),max(products))

    def layout(self):
        for bits in (8,16,32,64,128):
            low,high=(0,(1<<bits)-1) if self.low>=0 else (-(1<<(bits-1)),(1<<(bits-1))-1)
            if low<=self.low and self.high<=high:
                return dict(storage_bits=bits,signed=self.low<0)
        return dict(storage_bits=None,requires='explicit wide/exact representation; no silent boxing')


def main():
    # The oracle enumerates concrete operations independently of the range formulas.
    domains=[Domain(-8,-2),Domain(-3,5),Domain(0,0),Domain(0,7),Domain(2,9)]
    checks=0
    for a in domains:
        for b in domains:
            for name,operation in [('add',lambda x,y:x+y),('sub',lambda x,y:x-y),('mul',lambda x,y:x*y)]:
                inferred=getattr(a,name)(b)
                values=[operation(x,y) for x in range(a.low,a.high+1) for y in range(b.low,b.high+1)]
                assert inferred.low==min(values) and inferred.high==max(values),(a,b,name)
                checks+=len(values)
    examples=[('channel',Domain(0,255)),('two channels added',Domain(0,255).add(Domain(0,255))),
              ('bounded square',Domain(0,100).mul(Domain(0,100))),
              ('100 bounded squares summed',Domain(0,100).mul(Domain(0,100)).mul(Domain(0,100))),
              ('temperature in tenths',Domain(-400,1250)),('validated index',Domain(0,999999)),
              ('large exact account domain',Domain(-(10**12),10**12)),
              ('wide multiplication',Domain(-(1<<63),(1<<63)-1).mul(Domain(-(1<<63),(1<<63)-1))),
              ('beyond supported primitive layouts',Domain(0,1<<200))]
    rows=[dict(name=name,range=[d.low,d.high],**d.layout()) for name,d in examples]
    assert rows[0]['storage_bits']==8 and rows[1]['storage_bits']==16
    assert rows[2]['storage_bits']==16 and rows[3]['storage_bits']==32
    assert rows[-2]['storage_bits']==128 and rows[-1]['storage_bits'] is None
    for row in rows:
        if row['storage_bits'] is None:continue
        bits=row['storage_bits'];low=-(1<<(bits-1)) if row['signed'] else 0
        high=(1<<(bits-1))-1 if row['signed'] else (1<<bits)-1
        assert low<=row['range'][0]<=row['range'][1]<=high
    rejected=0
    try:Domain(1,0)
    except ValueError:rejected+=1
    report=dict(scope='Python interval/layout design probe only; no source inference, native code generation, byte saving or compiler-speed claim',
                exhaustive_concrete_operation_checks=checks,operation_domain_combinations=75,invalid_domains_rejected=rejected,
                examples=rows,limitations=['Only bounded interval add/sub/mul; no relational facts, loops, division, floats, effects, aliasing, ABI layout or proof of an entire compiler',
                                          '8/16/32/64/128 are illustrative backend storage classes; semantic domains and operator policies must be specified separately'])
    path=Path(__file__).resolve().parents[1]/'docs/vive/results/numeric-domains.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
