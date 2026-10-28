use std::io::{self, BufRead};

struct Duty(Box<[u64; 2]>);
fn duty(x:u64)->Duty { Duty(Box::new([x,x^90])) }
fn fold(h:&mut u64,x:u64) { *h=h.wrapping_mul(33).wrapping_add(x); }
fn scan(h:&mut u64, data:&[Duty], phase:u64) {
    fold(h,phase); fold(h,data.len() as u64);
    for x in data { fold(h,x.0[0]); }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let row: Vec<u64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let (n,spare,refill,base)=(row[0] as usize,row[1] as usize,row[2],row[3]);
        let mut v=Vec::with_capacity(n+spare);
        v.extend((0..n).map(|i|duty(base.wrapping_add(i as u64))));
        let owners: Vec<_>=v.iter().map(|x|x.0.as_ptr()).collect();
        let before=v.as_ptr();
        let old_cap=v.capacity();
        let mut h=7;
        fold(&mut h,old_cap as u64);
        scan(&mut h,&v,0);
        let boxed=v.into_boxed_slice();
        let boxed_ptr=boxed.as_ptr();
        assert!(n==0 || old_cap!=n || before==boxed_ptr);
        assert!(boxed.iter().zip(&owners).all(|(d,p)|d.0.as_ptr()==*p));
        scan(&mut h,&boxed,1);
        let mut v=boxed.into_vec();
        assert_eq!(v.capacity(),n);
        assert!(n==0 || v.as_ptr()==boxed_ptr);
        assert!(v.iter().zip(&owners).all(|(d,p)|d.0.as_ptr()==*p));
        fold(&mut h,v.capacity() as u64);
        scan(&mut h,&v,2);
        if refill!=0 {v.push(duty(base.wrapping_add(n as u64).wrapping_add(1000)));}
        while let Some(x)=v.pop() {fold(&mut h,x.0[0]);}
        println!("{h}");
    }
}
