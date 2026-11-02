mod views;
use views::*;
unsafe fn probe(p:*const u8,n:usize,score:*mut u64,wide:bool)->bool{
    const SIZES:[[usize;10];2]=[[13,14,16,18,20,21,27,32,6,0],[18,24,33,37,41,47,51,59,61,6]];
    if !admit([read(p,n),out(score)]){return false}let src=bytes(p,n);let(mut at,mut good,mut bad)=(0,0,0);
    while at<n{let toc=src[at];let mode=((toc>>3)&15) as usize;
        if toc&7!=4 || mode>=9+wide as usize{good=0;bad+=1;at+=1;continue}
        let end=at+SIZES[wide as usize][mode];
        let different=src.get(at+1..end).is_none_or(|body|{let mut chunks=body.chunks_exact(8);
            chunks.any(|c|c!=[toc;8]) || chunks.remainder().iter().any(|&b|b!=toc)});
        if different{good+=1}at=end
    }
    *score=if good>100 && bad<good/16{26}else{0};true
}
#[no_mangle]
pub unsafe extern "C" fn rust_format_amr_nb(p:*const u8,n:usize,score:*mut u64)->bool{probe(p,n,score,false)}
#[no_mangle]
pub unsafe extern "C" fn rust_format_amr_wb(p:*const u8,n:usize,score:*mut u64)->bool{probe(p,n,score,true)}
