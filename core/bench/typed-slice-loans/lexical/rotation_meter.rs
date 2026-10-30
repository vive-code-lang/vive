use std::{env,hint::black_box};

unsafe extern "C" {
    fn rotation_meter(active:u64)->bool;
    fn vive_rotate_words(n:u64,outer:u64,amount:u64,direction:u64,result:*mut u64)->bool;
    fn vive_rotate_boxes(n:u64,outer:u64,amount:u64,direction:u64,result:*mut u64)->bool;
}

fn stock<T>(items:&mut [T], outer:usize, amount:usize, right:bool) {
    let items=black_box(items);
    unsafe {rotation_meter(1);}
    let (_,child)=items.split_at_mut(outer);
    if right {child.rotate_right(amount)} else {child.rotate_left(amount)}
    black_box(child);
    unsafe {rotation_meter(0);}
}

fn digest(words:impl Iterator<Item=u64>)->u64 {
    words.fold(7u64,|h,value|h.wrapping_mul(33).wrapping_add(value))
}

fn main() {
    let mut args=env::args().skip(1);
    let arm=args.next().unwrap();
    let [n,outer,amount,right,boxed]=std::array::from_fn(|_|args.next().unwrap().parse::<usize>().unwrap());
    let input=|| (1..=n as u64).collect::<Vec<_>>();
    let answer=if arm=="vive" {
        let function=if boxed==1 {vive_rotate_boxes} else {vive_rotate_words};
        let mut result=0;
        assert!(unsafe {function(n as u64,outer as u64,amount as u64,right as u64,&mut result)});
        result
    } else if boxed==1 {
        let mut boxes:Vec<Box<[u64]>>=(1..=n as u64).map(|w|Box::from([w])).collect();
        stock(&mut boxes,outer,amount,right==1);
        digest(boxes.into_iter().rev().map(|b|b[0]))
    } else {
        let mut words=input();
        stock(&mut words,outer,amount,right==1);
        digest(words.into_iter().rev())
    };
    let mut expected=input();
    let suffix=&mut expected[outer..];
    let length=suffix.len();
    let cut=if right==1 {length-amount} else {amount};
    let ordered=suffix[cut..].iter().chain(&suffix[..cut]).copied().collect::<Vec<_>>();
    suffix.copy_from_slice(&ordered);
    assert_eq!(answer,digest(expected.into_iter().rev()));
    println!("{answer}");
}
