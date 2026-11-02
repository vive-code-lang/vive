use regolith::MergeOperator;
use std::hint::black_box;
use std::time::Instant;
use storage::merge::{vector, DefraMergeOperator};
use storage::vector::{encode_node, Node, NodeId};

fn source(n: usize, adjust: i32, salt: u64) -> Vec<u8> {
    let mut operand = vector::links(0,0);
    operand.truncate(operand.len()-12);
    for k in 0..n {
        operand.extend_from_slice(&((k as u32).wrapping_add(salt as u32)).to_be_bytes());
        operand.extend_from_slice(&((k as u64).wrapping_mul(29).wrapping_add(salt)).to_be_bytes());
    }
    match adjust {
        -1 if n>0 => { operand.pop(); },
        1 => operand.push(173),
        _ => {},
    }
    operand
}

fn bytes(result: Option<Vec<u8>>) -> String {
    result.map_or("-".to_owned(),|x| x.iter().map(|v|format!("{v:02x}")).collect())
}

fn node_operand(n: usize, seed: u64) -> Vec<u8> {
    let mut operand = vector::links(0,0);
    operand.truncate(operand.len()-12);
    for k in 0..n {
        operand.extend_from_slice(&((k % 2) as u32).to_be_bytes());
        operand.extend_from_slice(&((k as u64).wrapping_mul(53).wrapping_add(seed)).to_be_bytes());
    }
    operand
}

fn main(){
    let args:Vec<_>=std::env::args().collect();
    let op=DefraMergeOperator;
    let key=b"node";
    let base=encode_node(&Node::new(NodeId(7),vec![0.25,0.75],1));
    if args.len()==1 {
        for n in [0,1,2,3,7,8,15,16,31,32,63,64] {
            for trim in [-1,0,1] {for seed in [0,1,127,u64::MAX] {
                let left=source(n,trim,seed);
                for part in [&[][..], &[0], &[1], &[3,7], &[9,1,17]] {
                    println!("t {n} {trim} {seed} {part:?} {}",op.touches(key,&left,part));
                }
                for (other,trim2) in [(0,0),(1,0),(3,-1),(7,0)] {
                    let right=source(other,trim2,seed.wrapping_add(59));
                    println!("f {n} {trim} {seed} {other} {trim2} {}",bytes(op.partial_merge(key,&left,&right)));
                }
            }}
        }
        for (live,waste) in [(0,0),(1,7),(i64::MIN,u64::MAX)] {
            let original=vector::counts(live,waste);
            for size in 0..=original.len() {
                for part in [&[1][..], &[8]] {
                    println!("c {live} {waste} {size} {part:?} {}",op.touches(key,&original[..size],part));
                }
            }
        }
        for n in [0,1,4,8,16] { for seed in [0,1,3] {
            let operand=node_operand(n,seed);
            println!("node {n} {seed} {}",bytes(op.full_merge(key,Some(&base),&[&operand])));
        }}
        return;
    }
    let call=&args[1];
    let n:usize=args[2].parse().unwrap();
    let trim:i32=args[3].parse().unwrap();
    let reps:usize=args[4].parse().unwrap();
    let cases:Vec<_>=(0..32).map(|i|if call=="full" {node_operand(n,i)} else {source(n,trim,i)}).collect();
    let right=source(1,0,71);
    let parts=if call=="touch-hit" { [1u32,7] } else { [3,7] };
    let mut result=0u64;
    let start=Instant::now();
    for i in 0..reps {
        let left=black_box(&cases[i&31]);
        if call=="full" {
            let stored=op.full_merge(key,Some(black_box(&base)),&[left]);
            result=result.wrapping_add(black_box(stored).map_or(0,|bytes|bytes.len() as u64));
        } else if call=="fold" {
            let folded=op.partial_merge(key,left,black_box(&right));
            result=result.wrapping_add(black_box(folded).map_or(0,|bytes|bytes.len() as u64));
        } else {
            result+=black_box(op.touches(key,left,black_box(&parts))) as u64;
        }
    }
    println!("{} {} {}",start.elapsed().as_nanos(),reps,result);
}
