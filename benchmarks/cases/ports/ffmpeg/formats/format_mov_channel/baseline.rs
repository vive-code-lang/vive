mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_mov_channel(p:*const u8,pn:usize,r:*const u8,rn:usize,ids:*const u8,n:usize,ch:u64,order:u64,mask:u64,be:u64,tag:*mut u64,bitmap:*mut u64,mode:*mut u64)->bool{
    if !admit([read(p,pn),read(r,rn),read(ids,n),out(tag),out(bitmap),out(mode)]){return false}
    let (prefs,registry,channels)=(bytes(p,pn),bytes(r,rn),bytes(ids,n));
    let word=|v:&[u8],at:usize|->Option<u32>{let b=v.get(at..)?.get(..4)?.try_into().unwrap();Some(if be!=0{u32::from_be_bytes(b)}else{u32::from_le_bytes(b)})};
    for i in (0..pn).step_by(4){let Some(candidate)=word(prefs,i)else{return false};if candidate==0{break}if (candidate&65535) as u64!=ch{continue}
        let mut at=0;loop{let Some(key)=word(registry,at)else{return false};let size=(key&65535) as usize;
            if size==0{
                if ch==0{*tag=candidate as u64;*bitmap=0;*mode=0;return true}
                break
            }
            at+=4;if key==candidate{let mut matched=true;
                for j in 0..size{let(Some(a),Some(b))=(word(registry,at+4*j),word(channels,4*j))else{return false};if a!=b{matched=false;break}}
                if matched{*tag=candidate as u64;*bitmap=0;*mode=0;return true}break
            }at+=4*size;
        }
    }
    let native=order==1 && mask<0x40000;*tag=if native{0x10000}else{0};*bitmap=if native{mask}else{0};*mode=if native{0}else if order==0{2}else{1};true
}
