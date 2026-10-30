use std::{env,hint::black_box};

unsafe extern "C" {
    fn rotation_meter(active:u64)->bool;
    fn vive_edit_words(n:u64,cut:u64,dir:u64,result:*mut u64)->bool;
    fn vive_edit_boxes(n:u64,cut:u64,dir:u64,result:*mut u64)->bool;
}

fn stock<T>(v:&mut [T], cut:usize, dir:u64, mut edit:impl FnMut(&mut T,u64)) {
    let data=black_box(v);
    unsafe { rotation_meter(1); }
    let (_,s)=data.split_at_mut(cut);
    match dir {
        0 => {for (i,r) in s.iter_mut().enumerate(){edit(r,i as u64+1);}},
        1 => {for (i,r) in s.iter_mut().rev().enumerate(){edit(r,i as u64+1);}},
        _ => {let mut at=0;let mask=s.len()-1;
              for i in 0..s.len(){edit(s.get_mut(at).unwrap(),i as u64+1);at=(at+17)&mask;}},
    }
    black_box(s);
    unsafe { rotation_meter(0); }
}
fn fold(h:u64,v:u64)->u64 { h.wrapping_mul(33).wrapping_add(v) }

fn main() {
    let mut args=env::args().skip(1);
    let arm=args.next().unwrap();
    let [n,cut,dir,boxed]=std::array::from_fn(|_|args.next().unwrap().parse::<u64>().unwrap());
    let digest=if arm=="rust" {
        if boxed!=0 {
            let mut data:Vec<_>=(1..=n).map(Box::new).collect();
            stock(&mut data,cut as usize,dir,|r,v|**r+=v);
            data.into_iter().rev().fold(7,|h,r|fold(h,*r))
        } else {
            let mut data:Vec<_>=(1..=n).collect();
            stock(&mut data,cut as usize,dir,|r,v|*r+=v);
            data.into_iter().rev().fold(7,fold)
        }
    } else {
        let mut h=0;
        let entry=if boxed!=0 {vive_edit_boxes} else {vive_edit_words};
        assert!(unsafe{entry(n,cut,dir,&mut h)});h
    };
    println!("{digest}");
}
