use std::{io::{self,BufRead},panic::{catch_unwind,AssertUnwindSafe}};
struct Resident{rank:u64,id:u64,owner:Box<[u64;2]>}
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    let stable = std::env::args().nth(1).as_deref() == Some("stable");
    for line in io::stdin().lock().lines(){
        let xs:Vec<u64>=line.unwrap().split_whitespace().map(|v|v.parse().unwrap()).collect();
        let (n,cut,half,shape,rev,block)=(xs[0],xs[1],xs[2],xs[3],xs[4],xs[5]);
        let mut all:Vec<Resident>=(0..n).map(|i|{
            let id=i+1;let rank=match shape{0=>i,1=>n-i,2=>(i*11939+17)%23,3=>1,_=>i.min(n-i)};
            Resident{rank,id,owner:Box::new([id,id^90])}
        }).collect();
        let originals:Vec<_>=all.iter().map(|x|x.owner.as_ptr()).collect();
        let ok=if cut>n{false}else{
            let (left,right)=all.split_at_mut(cut as usize);
            let child=if half==0{left}else{right};
            let compare = |a: &Resident, b: &Resident| {
                if a.id==block || b.id==block{panic!("refused")}
                let order=a.rank.cmp(&b.rank);if rev==0{order}else{order.reverse()}
            };
            catch_unwind(AssertUnwindSafe(|| {
                if let Some(&rank) = xs.get(6) {
                    child.select_nth_unstable_by(rank as usize, compare);
                } else if stable {
                    child.sort_by(compare);
                } else {
                    child.sort_unstable_by(compare);
                }
            })).is_ok()
        };
        print!("{}",ok as u8);
        for item in all.iter(){
            assert_eq!(item.owner.as_ptr(),originals[(item.id-1) as usize]);
            assert_eq!(*item.owner,[item.id,item.id^90]);
            print!(" {}",item.id);
        }
        println!();
    }
}
