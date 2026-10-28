use std::io::{self,BufRead};

fn observe(h:u64,value:&[u64])->u64 {
    h.wrapping_mul(33).wrapping_add(value[0]).wrapping_mul(33).wrapping_add(value[1])
}

fn run(a:&[u64])->(u64,Vec<(usize,usize)>,Vec<usize>) {
    let [n,first,amount,skip,mode]:[u64;5]=a.try_into().unwrap();
    let cells:Vec<Box<[u64]>>=(0..n).map(|i|Box::from([i,i^90])).collect();
    let Some(data)=first.checked_add(amount).and_then(|end|cells.get(first as usize..end as usize))
        else { return (23,Vec::new(),Vec::new()); };
    let mut it=data.iter();let mut copy=it.clone();
    let mut h=7u64;let mut ids=Vec::new();let mut views=vec![(0,data.len())];
    if let Some(held)=copy.next() {
        let _=copy.next_back();drop(copy);
        ids.push(held[0] as usize);h=observe(h,held);
    }
    let initial=it.as_slice();
    let mut step=0u64;
    loop {
        let s=it.as_slice();
        let index=if s.is_empty(){0}else{(s[0][0]-first) as usize};
        views.push((index,s.len()));
        h=h.wrapping_mul(33).wrapping_add(it.len() as u64);
        let back=(mode&1)^(if mode>=2 {step&1} else {0});
        let item=if step==0 {if back==0 {it.nth(skip as usize)} else {it.nth_back(skip as usize)}}
                 else if back==0 {it.next()} else {it.next_back()};
        let Some(value)=item else {break;};
        ids.push(value[0] as usize);h=observe(h,value);step+=1;
    }
    assert!(it.next().is_none() && it.next_back().is_none() && it.as_slice().is_empty());
    views.push((0,0));
    h=h.wrapping_mul(33).wrapping_add(initial.len() as u64);
    (h,views,ids)
}

fn main() {
    let held=std::env::args().nth(1).as_deref()==Some("--held");
    for line in io::stdin().lock().lines() {
        let a:Vec<u64>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        if held {
            struct Duty(Box<[u64]>);
            let data=[Duty(Box::from([a[0],a[0]^90])),Duty(Box::from([a[1],a[1]^90]))];
            let mut it=data.iter();let sel=if a[3]==0 {it.nth(a[2] as usize)} else {it.nth_back(a[2] as usize)};
            drop(it);
            println!("{}",(7u64*33).wrapping_add(sel.map_or(17,|d|d.0[0])));
            continue;
        }
        let (h,views,ids)=run(&a);
        let v=views.iter().map(|&(i,n)|if n==0{"-,0".into()}else{format!("{i},{n}")}).collect::<Vec<_>>().join(" ");
        let x=ids.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
        println!("{h}|{v}|{x}");
    }
}
