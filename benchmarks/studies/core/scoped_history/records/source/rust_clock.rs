mod a0_last_field;
mod a0_root_partial;
mod a0_last_record;
mod a1_last_field;
mod a1_root_partial;
mod a1_last_record;
mod a2_last_field;
mod a2_root_partial;
mod a2_last_record;
type Run=for<'a> fn(&'a [u8],&'a [u8],u64,u64)->Option<u64>;
fn tuned<'a,const MODE: usize>(a:&'a [u8],_:&'a [u8],pos:u64,limit:u64)->Option<u64>{
    if pos>=limit {return Some(if MODE==2 {177} else {1})}
    let tail=a.get(pos as usize..).unwrap_or(&[]);
    let required=1+(limit-1-pos)/6;
    let fitted=tail.len() as u64/6;let full=required<=fitted;
    if full && MODE<2 {return Some(1)}
    let stop=required.min(fitted) as usize*6;
    if !full && tail.len()-stop>=2 {
        return Some(u16::from_be_bytes(tail[stop..stop+2].try_into().unwrap()) as u64);
    }
    if !full && MODE==1 {return Some(pos+stop as u64)}
    Some(if stop==0 {177} else {u32::from_le_bytes(tail[stop-4..stop].try_into().unwrap()) as u64})
}
unsafe extern "C" {
 fn cpp_last(p:*const u8,n:usize,pos:u64,lim:u64)->u64;
 fn cpp_root(p:*const u8,n:usize,pos:u64,lim:u64)->u64;
 fn cpp_value(p:*const u8,n:usize,pos:u64,lim:u64)->u64;
}
fn cpp<'a,const MODE: usize>(a:&'a [u8],_:&'a [u8],pos:u64,lim:u64)->Option<u64>{
    let run=match MODE {0=>cpp_last,1=>cpp_root,_=>cpp_value};
    Some(unsafe {run(a.as_ptr(),a.len(),pos,lim)})
}

const RUNS:[[Run;3];5]=[[a0_last_field::evaluate,a0_root_partial::evaluate,a0_last_record::evaluate],[a1_last_field::evaluate,a1_root_partial::evaluate,a1_last_record::evaluate],[a2_last_field::evaluate,a2_root_partial::evaluate,a2_last_record::evaluate],[tuned::<0>,tuned::<1>,tuned::<2>],[cpp::<0>,cpp::<1>,cpp::<2>]];
use std::hint::black_box;
use std::time::Instant;
#[inline(never)]
fn timed(arm: usize, root: usize, frames: &[(&[u8],u64,u64)], reps: usize) -> (u128,u64) {
    let f = RUNS[arm][root];
    let start=Instant::now();
    let mut sum=0u64;
    for i in 0..reps {
        let (bytes,pos,limit)=black_box(frames[i&31]);
        sum=sum.wrapping_add(black_box(f(bytes,&[],pos,limit)).unwrap());
    }
    (start.elapsed().as_nanos(),sum)
}
fn main(){
    let a:Vec<_>=std::env::args().collect();if a.len()==1 {
        let mut s=915537u64;let mut next=||{s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);s ^ (s>>31)};
        let mut count=0;
        for _ in 0..12000 {
            let n=(next()%901) as usize;let b:Vec<_>=(0..n).map(|_|next() as u8).collect();
            let p=match next()%8 {0=>u64::MAX,1=>u64::MAX-1,2=>n as u64,_=>next()%37};
            let limit=match next()%7 {0=>u64::MAX,1=>p,2=>n as u64,_=>next()%1100};
            for root in 0..3 {
                let want=RUNS[0][root](&b,&[],p,limit);
                for role in &RUNS[1..] {assert_eq!(role[root](&b,&[],p,limit),want);}
                count+=1;
            }
        }
        println!("{count} replay results per arm");return;
    }let arm=a[1].parse().unwrap();let root=a[2].parse().unwrap();
    let rows=a[3].parse::<usize>().unwrap();let case=&a[4];let reps=a[5].parse::<usize>().unwrap();
    let n=rows*6;
    let data:Vec<u8>=(0..n+8).map(|i|(i*71+23) as u8).collect();
    let frames:Vec<_>=(0..32).map(|i|{
        let bias=(i%3) as usize;
        let (sz,pos,limit)=match case.as_str(){
            "fit"=>(bias+n,bias as u64,(bias+n) as u64),
            "short-first"=>(bias+n-5,bias as u64,(bias+n) as u64),
            "short-second"=>(bias+n-2,bias as u64,(bias+n) as u64),
            "early"=>(bias+2,bias as u64,(bias+n) as u64),
            "empty"=>(bias,18446744073709551615,42),
            _=>unreachable!(),
        };
        (&data[..sz],pos,limit)
    }).collect();
    let (ns,sum)=timed(arm,root,&frames,reps);
    println!("{ns} {reps} {sum}");
}
