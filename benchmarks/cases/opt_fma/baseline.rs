mod view;
extern "C" {fn opt_fma_environment()->bool;}
const LANE:[usize;8]=[2,0,3,5,1,4,7,6];
unsafe fn read(p:*const u8)->f32 { f32::from_bits(u32::from_le(p.cast::<u32>().read_unaligned())) }

#[no_mangle]
pub unsafe extern "C" fn rust_opt_fma(x:*const u8,nx:usize,y:*const u8,ny:usize,s:*mut u8,ns:usize,
    repeats:u64,start:u64,other:u64,groups:u64,done:*mut u64)->bool {
    if !opt_fma_environment() || !view::admitted(x as usize,nx,done) || !view::admitted(y as usize,ny,done)
        || !view::admitted(s as usize,ns,done) || !view::disjoint(x as usize,nx,s as usize,ns)
        || !view::disjoint(y as usize,ny,s as usize,ns) {return false}
    for _ in 0..repeats {
        if ns<32 {return false}
        let mut a=std::array::from_fn::<_,8,_>(|k|read(s.add(4*k)));
        let(mut i,mut j,mut count)=(start as usize,other as usize,groups);
        while count>0 && i<=nx && nx-i>=32 && j<=ny && ny-j>=32 {
            for (k,&lane) in LANE.iter().enumerate() {a[lane]=read(x.add(i+4*k)).mul_add(read(y.add(j+4*k)),a[lane]);}
            i+=32;j+=32;count-=1;
        }
        for (k,v) in a.iter().enumerate() {s.add(4*k).cast::<u32>().write_unaligned(v.to_bits().to_le());}
        for (k,v) in [i as u64,j as u64,count].iter().enumerate() {
            let at=32+8*k;if ns-at<8 {return false}
            s.add(at).cast::<u64>().write_unaligned(v.to_le());
        }
    }
    *done=repeats;true
}
