// SPDX-License-Identifier: LGPL-2.1-or-later
use std::{alloc::{alloc,alloc_zeroed,dealloc,realloc,Layout},ptr,sync::atomic::{AtomicU32,Ordering}};
struct Buffer { refs:AtomicU32, data:*mut u8, layout:Layout, reallocatable:bool }
#[repr(C)]
#[derive(Clone,Copy)]
struct Ref { buffer:*mut Buffer,data:*mut u8,size:usize }

unsafe fn allocate(size:usize,zero:bool,reallocatable:bool)->*mut Ref {
    let Ok(layout)=Layout::array::<u8>(size.max(1)) else{return ptr::null_mut()};
    let data=if zero {alloc_zeroed(layout)}else{alloc(layout)};
    if data.is_null(){return ptr::null_mut();}
    let buffer=Box::into_raw(Box::new(Buffer{refs:AtomicU32::new(1),data,layout,reallocatable}));
    Box::into_raw(Box::new(Ref{buffer,data,size}))
}
unsafe fn release(header:*mut Buffer) {
    if (*header).refs.fetch_sub(1,Ordering::AcqRel)==1 {
        let buffer=Box::from_raw(header);dealloc(buffer.data,buffer.layout);
    }
}
unsafe fn clone(src:*mut Ref)->*mut Ref {
    let fresh=Box::into_raw(Box::new(*src));
    (*(*src).buffer).refs.fetch_add(1,Ordering::Relaxed);
    fresh
}
unsafe fn drop_slot(slot:*mut *mut Ref) {
    if !slot.is_null() && !(*slot).is_null() {
        let old=Box::from_raw(ptr::replace(slot,ptr::null_mut()));release(old.buffer);
    }
}
unsafe fn copy(old:*mut Ref,size:usize,reallocatable:bool)->usize {
    let fresh=allocate(size,false,reallocatable);if fresh.is_null(){return 1;}
    let new=Box::from_raw(fresh);ptr::copy_nonoverlapping((*old).data,new.data,size.min((*old).size));
    let previous=(*old).buffer;*old=*new;release(previous);0
}
#[no_mangle]
pub unsafe extern "C" fn operation(op:u64,a:usize,b:usize,out:&mut usize)->bool {
    let r=a as *mut Ref;
    let slot=a as *mut *mut Ref;
    *out=match op {
        0=>allocate(a,b!=0,false) as usize,
        1=>clone(r) as usize,
        2=>{drop_slot(slot);0},
        3=>usize::from((*(*r).buffer).refs.load(Ordering::SeqCst)==1),
        4=>{let old=*slot;if (*(*old).buffer).refs.load(Ordering::SeqCst)==1{0}else{copy(old,(*old).size,false)}},
        5=>{
            let old=*slot;
            if old.is_null(){*slot=allocate(b,false,true);usize::from((*slot).is_null())}
            else if (*old).size==b{0}
            else {
                let header=&mut *(*old).buffer;
                if !header.reallocatable || header.refs.load(Ordering::SeqCst)!=1 || header.data!=(*old).data {
                    copy(old,b,true)
                } else if let Ok(layout)=Layout::array::<u8>(b.max(1)) {
                    let data=realloc(header.data,header.layout,layout.size());
                    if data.is_null(){1}else{header.data=data;header.layout=layout;(*old).data=data;(*old).size=b;0}
                }else{1}
            }
        },
        6=>{
            let src=b as *mut Ref;
            if src.is_null(){drop_slot(slot);}
            else if !(*slot).is_null() && (**slot).buffer==(*src).buffer{**slot=*src;}
            else {let fresh=clone(src);drop_slot(slot);*slot=fresh;}0
        },
        _=>return false
    };true
}
