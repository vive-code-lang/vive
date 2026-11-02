mod range {include!("ranges.rs");}use range::*;
fn fill<const P:usize,const N:usize>(buf:&mut [u8]){let tile:[u8;N]=std::array::from_fn(|i|buf[i%P]);for dest in buf[P..].chunks_mut(N){dest.copy_from_slice(&tile[..dest.len()]);}}
#[no_mangle]pub unsafe extern "C" fn rust_video_backptr(p:*mut u8,n:usize,back:u64,count:u64,out:*mut u64)->bool{
    if !admitted([write(p,n),result(out)]){return false;}if back==0{out.write(0);return true;}
    if back>n as u64||count>n as u64-back{return false;}
    let b=std::slice::from_raw_parts_mut(p,(back+count) as usize);
    match back{1=>{let v=b[0];b[1..].fill(v);},2=>fill::<2,16>(b),3=>fill::<3,24>(b),4=>fill::<4,32>(b),
        _=>{let mut done=back as usize;while done<b.len(){let(a,z)=b.split_at_mut(done);let m=a.len().min(z.len());z[..m].copy_from_slice(&a[..m]);done+=m;}}}
    out.write(count);true
}
