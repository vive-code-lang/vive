use regolith::MergeOperator;
use storage::merge::{vector,DefraMergeOperator};
use storage::vector::{Node,NodeId,encode_node};
use std::io::{self,Write};
fn next(s:&mut u64) -> u64 {
    *s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s ^ (*s >> 29)
}
fn base(s:&mut u64, k:u64) -> Vec<u8> {
    let height=[15,16,17,31,63,64,65,95][(next(s)%8) as usize];
    let mut node=Node::new(NodeId(if k%7==0 {u64::MAX} else {7}),vec![0.25, -0.0,0.5],height);
    node.deleted=k%4==0;
    for (i,ns) in node.layers.iter_mut().enumerate() { if (i+k as usize)%11>2 { continue; }
        for _ in 0..(next(s)%14) {
            let r=next(s);ns.push(NodeId(match r%5 {0=>node.id.0,1=>u64::MAX,_=>r%9}));
        }
    }
    encode_node(&node)
}
fn operand(s:&mut u64,k:u64,i:usize)->Vec<u8>{
    let mut out=vector::links(0,0);
    out.truncate(out.len()-12);
    let rows=match k%13 {0=>0,1=>1,2=>32,_=>(next(s)%13+1) as usize};
    for row in 0..rows {
        let layer=match k%7 {0=>15,1=>16,2 if row+1==rows=>u32::MAX,_=>[0,1,15,16,17,31,63,64,65,95][(next(s)%10) as usize]};
        let n=next(s);let id=match n%5 {0=>u64::MAX,1=>7,2=>0,_=>n%11};
        out.extend_from_slice(&layer.to_be_bytes());out.extend_from_slice(&id.to_be_bytes());
    }
    if i==1 && k%17==0 {out.pop();}
    if i==2 && k%23==0 {out=vector::counts(-1,2);}
    out
}
fn main(){
    let op=DefraMergeOperator;
    let mut s=309919;
    let mut out=io::BufWriter::new(io::stdout().lock());
    for k in 0..2048u64 {
        let mut node=base(&mut s,k);
        if k%31==0 {node.truncate(node.len()/2);}
        let ops:Vec<_>=(0..(k%5) as usize).map(|i|operand(&mut s,k,i)).collect();
        let slices:Vec<_>=ops.iter().map(Vec::as_slice).collect();
        let base=if k%29==0 {None} else {Some(node.as_slice())};
        let result=op.full_merge(b"node",base,&slices);
        write!(out,"{k} ").unwrap();
        match result {
            None=>write!(out,"-").unwrap(),
            Some(v)=>for b in v {write!(out,"{b:02x}").unwrap()},
        }
        writeln!(out).unwrap();
    }
}
