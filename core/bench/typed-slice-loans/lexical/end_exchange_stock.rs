use std::io::{self,BufRead};
use std::mem;

struct Duty(Box<[u64;2]>);
impl Duty {
    fn new(id:u64)->Self {Self(Box::new([id,id^90]))}
    fn id(&self)->u64 {
        assert_eq!(self.0[1],self.0[0]^90);
        self.0[0]
    }
}

fn exchange(root:&mut [Duty],outer:usize,side:u64,at:usize,last:bool,first:&mut Duty,second:&mut Duty)->u64 {
    let Some((left,right))=root.split_at_mut_checked(outer) else {return 1};
    let selected=if side==0{left}else{right};
    let pair=if last{selected.split_last_mut()}else{selected.split_first_mut()};
    let Some((one,rest))=pair else{return 2};
    mem::swap(one,first);
    let Some(other)=rest.get_mut(at) else{return 3};
    mem::swap(other,second);
    0
}

fn main() {
    for row in io::stdin().lock().lines() {
        let fields:Vec<u64>=row.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        let [outer,side,at,selector]=fields[..] else {panic!("bad case")};
        let mut root=[11,22,33,44].map(Duty::new);
        let (mut first,mut second)=(Duty::new(101),Duty::new(202));
        let original:Vec<_>=root.iter().chain([&first,&second]).map(|v|(v.id(),v.0.as_ptr())).collect();
        let status=exchange(&mut root,outer as usize,side,at as usize,selector>=8,&mut first,&mut second);
        let mut values:Vec<_>=root.iter().chain([&first,&second]).map(|v|{
            assert!(original.contains(&(v.id(),v.0.as_ptr())));
            v.id()
        }).collect();
        values.push(status);
        print!("{}",values[(selector&7) as usize]);
        for item in [&first,&second].into_iter().chain(root.iter().rev()){print!(" {}",item.id());}
        println!();
    }
}
