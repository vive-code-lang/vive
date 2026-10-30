use std::{cell::RefCell, io::{self,BufRead}, rc::Rc};

type Releases = Rc<RefCell<Vec<(u64,u64)>>>;
struct Ticket { ordinal:u64, tag:Box<u64>, releases:Releases }
impl Drop for Ticket {
    fn drop(&mut self) { self.releases.borrow_mut().push((self.ordinal,*self.tag)); }
}

fn edge<const N: usize>(words: &mut [Ticket], kind: u64, visit: &mut impl FnMut(&mut [Ticket]) -> bool) -> u64 {
    let accepted = match kind {
        4 => words.first_chunk_mut::<N>().is_some_and(|chunk| visit(chunk)),
        5 => words.last_chunk_mut::<N>().is_some_and(|chunk| visit(chunk)),
        6 => words.split_first_chunk_mut::<N>().is_some_and(|(first, rest)| visit(first) && visit(rest)),
        7 => words.split_last_chunk_mut::<N>().is_some_and(|(rest, last)| visit(rest) && visit(last)),
        _ => unreachable!(),
    };
    if accepted { 1 } else { 2 }
}

fn partition<const N: usize>(words: &mut [Ticket], kind: u64, visit: &mut impl FnMut(&mut [Ticket]) -> bool) -> u64 {
    let (rows, rest) = if kind & 1 == 1 {
        let (rest, rows) = words.as_rchunks_mut::<N>();
        (rows, rest)
    } else {
        words.as_chunks_mut::<N>()
    };
    let choice = (kind - 8) / 2;
    let index = match choice {
        1 => rows.len().wrapping_sub(1),
        2 => rows.len()/2,
        3 => rows.len(),
        _ => 0,
    };
    let accepted = (choice == 4 || rows.get_mut(index).is_some_and(|row| visit(row)))
        && (choice != 5 || rows.get_mut(index).is_some_and(|row| visit(row)))
        && visit(rest);
    if accepted { 1 } else { 2 }
}

fn chunk<const N: usize>(words: &mut [Ticket], kind: u64, visit: &mut impl FnMut(&mut [Ticket]) -> bool) -> u64 {
    if kind < 8 {
        return edge::<N>(words, kind, visit);
    }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| partition::<N>(words, kind, visit))).unwrap_or(2)
}

fn compare(n:usize, width:usize, kind:u64, back:bool, rest:bool, halt:u64, denied:u64)
    -> (bool,u64,u64,Vec<(u64,u64)>)
{
    let releases=Releases::default();
    let mut attempts=0;
    let mut allocate=|| {
        let i=attempts;
        attempts+=1;
        (i!=denied).then_some(i)
    };
    let mut words=Vec::with_capacity(n);
    let result=(||{
        if n>0 { allocate()?; }
        for i in 0..n {
            words.push(Ticket{ordinal:allocate()?,tag:Box::new(i as u64 & 1),releases:releases.clone()});
        }
        let mut spare=Ticket{ordinal:allocate()?,tag:Box::new(1),releases:releases.clone()};
        let mut entries=0;
        let mut visit=|chunk:&mut [Ticket]| {
            entries+=1;
            chunk.reverse();
            if let Some(first)=chunk.first_mut() { std::mem::swap(first,&mut spare); }
            entries!=halt
        };
        let select=|chunk:Option<&mut [Ticket]>,visitor:&mut dyn FnMut(&mut [Ticket])->bool|
            if chunk.is_some_and(visitor) {1} else {2};
        let code=if kind >= 4 {
            let start = usize::from(back && n != 0);
            let end = n - usize::from(rest && n > start);
            let child = &mut words[start..end];
            match width {
                0 => chunk::<0>(child, kind, &mut visit),
                1 => chunk::<1>(child, kind, &mut visit),
                2 => chunk::<2>(child, kind, &mut visit),
                3 => chunk::<3>(child, kind, &mut visit),
                5 => chunk::<5>(child, kind, &mut visit),
                6 => chunk::<6>(child, kind, &mut visit),
                9 => chunk::<9>(child, kind, &mut visit),
                10 => chunk::<10>(child, kind, &mut visit),
                16 => chunk::<16>(child, kind, &mut visit),
                17 => chunk::<17>(child, kind, &mut visit),
                _ => unreachable!(),
            }
        } else if width==0 {3} else {
            match kind {
                0=>{
                    let mut it=words.chunks_mut(width);
                    select(if back {it.next_back()} else {it.next()},&mut visit)
                }
                1=>{
                    let mut it=words.rchunks_mut(width);
                    select(if back {it.next_back()} else {it.next()},&mut visit)
                }
                2=>{
                    let mut it=words.chunks_exact_mut(width);
                    let code=select(if back {it.next_back()} else {it.next()},&mut visit);
                    code+if !rest {0} else if visit(it.into_remainder()) {4} else {8}
                }
                3=>{
                    let mut it=words.rchunks_exact_mut(width);
                    let code=select(if back {it.next_back()} else {it.next()},&mut visit);
                    code+if !rest {0} else if visit(it.into_remainder()) {4} else {8}
                }
                _=>unreachable!()
            }
        };
        drop(spare);
        Some(entries*16+code)
    })();
    while let Some(ticket)=words.pop() { drop(ticket); }
    let events=releases.take();
    (result.is_some(),result.unwrap_or(0),attempts,events)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let args:Vec<u64>=line.split_whitespace().map(|s|s.parse().unwrap()).collect();
        let [n,width,kind,back,rest,halt,denied]=args[..] else {panic!()};
        let (ok,result,attempts,releases)=compare(n as usize,width as usize,kind,back!=0,rest!=0,halt,denied);
        print!("{} {result} {attempts}",u8::from(ok));
        for (attempt,tag) in releases { print!(" {attempt}:{tag}"); }
        println!();
    }
}
