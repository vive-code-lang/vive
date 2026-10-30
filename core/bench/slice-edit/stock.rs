use std::{cell::RefCell, io::{self, BufRead}, rc::Rc};

struct Resident { id:u64, value:u64, releases:Rc<RefCell<Vec<u64>>> }
impl Drop for Resident {
    fn drop(&mut self) { self.releases.borrow_mut().push(self.id); }
}

fn case(n:usize, cut:usize, mode:u64, index:u64, options:u64, denied_visit:u64) -> (Vec<u64>,Vec<u64>) {
    let releases=Rc::new(RefCell::new(Vec::new()));
    let mut vec:Vec<_>=(1..=n as u64).map(|id|Resident{id,value:id*17,releases:releases.clone()}).collect();
    let mut seen=0u64;
    let mut order=7u64;
    let mut edit=|r:&mut Resident| -> Result<(),()> {
        seen+=1;
        order=order.wrapping_mul(33).wrapping_add(r.id);
        if options>>8==0 { r.value+=seen; } else {
            if seen==denied_visit { return Err(()); }
            *r=Resident{id:r.id+1000,value:r.value+seen,releases:releases.clone()};
        }
        if seen==options&255 { Err(()) } else { Ok(()) }
    };
    let outcome=vec.split_at_mut_checked(cut).ok_or(()).and_then(|(l,r)| {
        let child=if mode&1==0 {l} else {r};
        match mode>>1 {
            0 => child.first_mut().ok_or(()).and_then(&mut edit),
            1 => child.last_mut().ok_or(()).and_then(&mut edit),
            2 => child.get_mut(index as usize).ok_or(()).and_then(&mut edit),
            3 => child.iter_mut().try_for_each(&mut edit),
            4 => child.iter_mut().rev().try_for_each(&mut edit),
            _ => child.split_at_mut_checked(index as usize).and_then(|(_,r)|r.first_mut()).ok_or(()).and_then(&mut edit),
        }
    });
    let mut image=vec![u64::from(outcome.is_ok()),seen,order];
    while let Some(r)=vec.pop() { image.extend([r.id,r.value]); }
    let events=releases.take();
    (image,events)
}

fn main() {
    for line in io::stdin().lock().lines() {
        let row:Vec<u64>=line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let (image,events)=case(row[0] as usize,row[1] as usize,row[2],row[3],row[4],row[5]);
        println!("{} | {}",image.iter().map(u64::to_string).collect::<Vec<_>>().join(" "),
                 events.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
