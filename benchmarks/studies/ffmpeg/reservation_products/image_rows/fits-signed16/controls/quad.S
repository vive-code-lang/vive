/* The R57 four-way FITS row reconstructed from its retained x86-64
 * disassembly. Local labels replace addresses, and the two runtime
 * calls use their original Core and FITS implementations. */
.intel_syntax noprefix
.text
.globl vive_fits_decode_row
.type vive_fits_decode_row,@function
vive_fits_decode_row:
    push   rbp
    push   r15
    push   r14
    push   r13
    push   r12
    push   rbx
    sub    rsp,0x38
    test   rsi,rsi
    setne  bl
    je     .Lpc40191a
    xor    eax,eax
    test   rdi,rdi
    je     .Lpc402381
    mov    r10,rsi
    neg    r10
    cmp    r10,rdi
    jb     .Lpc402381
    test   rcx,rcx
    je     .Lpc401943
    lea    r10,[rcx-0x1]
    xor    eax,eax
    add    r10,rsi
    jb     .Lpc402381
    mov    r11,rdx
    sub    r11,rdi
    add    r11,rcx
    dec    r11
    cmp    r11,r10
    jae    .Lpc40191f
    jmp    .Lpc402381
.Lpc40191a:
    test   rcx,rcx
    je     .Lpc401943
.Lpc40191f:
    xor    eax,eax
    test   rdx,rdx
    je     .Lpc402381
    mov    r10,rcx
    neg    r10
    cmp    rdx,r10
    ja     .Lpc402381
    test   r9,r9
    jne    .Lpc40194e
    jmp    .Lpc40236a
.Lpc401943:
    xor    ebx,ebx
    test   r9,r9
    je     .Lpc40236a
.Lpc40194e:
    mov    r11,QWORD PTR [rsp+0xa0]
    mov    r12,QWORD PTR [rsp+0x98]
    mov    r13,QWORD PTR [rsp+0x78]
    xor    r15d,r15d
    cmp    r8,0x8
    setne  bpl
    movabs rax,0x406fe00000000000
    movabs r14,0x40efffe000000000
    cmove  r14,rax
    cmp    QWORD PTR [rsp+0x70],0x0
    je     .Lpc4019c8
    cmp    QWORD PTR [rsp+0x80],0x0
    jne    .Lpc401c0d
    movabs rax,0x3ff0000000000000
    cmp    r11,rax
    jne    .Lpc401c0d
    cmp    r8,0x8
    jne    .Lpc401b3e
    test   r12,r12
    jne    .Lpc401c0d
    jmp    .Lpc401be4
.Lpc4019c8:
    cmp    r8,0xffffffffffffffe0
    je     .Lpc401f83
    cmp    r8,0x8
    je     .Lpc401b64
    cmp    r8,0x10
    jne    .Lpc401c0d
    cmp    QWORD PTR [rsp+0x80],0x0
    jne    .Lpc401c0d
    mov    r9,rsi
    and    r9,0xfffffffffffffff8
    je     .Lpc402357
    movq   xmm0,r12
    mov    r12,r11
    movq   xmm1,r11
    xor    r8d,r8d
    movsd  xmm2,QWORD PTR [rip+.Lfits_scale]
    mov    r10,rcx
    mov    r11,rsi
    jmp    .Lpc401a4e
.Lpc401a22:
    shl    rbx,0x30
    shl    rax,0x20
    or     rax,rbx
    shl    r14d,0x10
    or     r14,rax
    or     r15,r14
    bswap  r15
    mov    rax,r15
    mov    QWORD PTR [rdx+r8*1],rax
    add    r8,0x8
    cmp    r8,r9
    jae    .Lpc40235d
.Lpc401a4e:
    sub    r11,0x8
    setb   bl
    xor    eax,eax
    sub    r10,0x8
    jb     .Lpc402381
    cmp    r8,rcx
    ja     .Lpc402381
    cmp    r8,rsi
    ja     .Lpc402381
    test   bl,bl
    jne    .Lpc402381
    mov    r14,QWORD PTR [rdi+r8*1]
    bswap  r14
    mov    rbx,r14
    mov    eax,r14d
    movsx  ebp,r14w
    sar    r14,0x30
    shr    rbx,0x20
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,r14d
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r14,xmm3
    sar    eax,0x10
    movsx  ebx,bx
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,ebx
    movzx  ebx,r14w
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r14,xmm3
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,eax
    movzx  eax,r14w
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r14,xmm3
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,ebp
    movzx  r14d,r14w
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r15,xmm3
    movzx  r15d,r15w
    test   r13,r13
    jne    .Lpc401a22
    shl    r15,0x30
    shl    r14,0x20
    or     r14,r15
    shl    eax,0x10
    or     rax,r14
    or     rax,rbx
    mov    QWORD PTR [rdx+r8*1],rax
    add    r8,0x8
    cmp    r8,r9
    jb     .Lpc401a4e
    jmp    .Lpc40235d
.Lpc401b3e:
    test   r12,r12
    je     .Lpc4020cf
    mov    r10w,0x8000
    movabs rax,0x40e0000000000000
    cmp    r12,rax
    je     .Lpc4020d2
    jmp    .Lpc401c0d
.Lpc401b64:
    mov    rax,r12
    or     rax,QWORD PTR [rsp+0x80]
    jne    .Lpc401c0d
    movabs rax,0x3f70101010101010
    cmp    r11,rax
    jne    .Lpc401c0d
    lea    rax,[rsp+0x30]
    mov    QWORD PTR [rsp+0x10],rdi
    mov    rdi,rax
    mov    QWORD PTR [rsp+0x18],rdx
    mov    r12,rcx
    mov    QWORD PTR [rsp],rsi
    mov    r13,r9
    mov    QWORD PTR [rsp+0x8],r8
    call   fits_quad_nearest_inexact
    mov    r11,QWORD PTR [rsp+0xa0]
    mov    r8,QWORD PTR [rsp+0x8]
    mov    r9,r13
    mov    r13,QWORD PTR [rsp+0x78]
    mov    rsi,QWORD PTR [rsp]
    mov    rcx,r12
    mov    r12,QWORD PTR [rsp+0x98]
    mov    rdi,QWORD PTR [rsp+0x10]
    mov    rdx,QWORD PTR [rsp+0x18]
    cmp    QWORD PTR [rsp+0x30],0x1
    jne    .Lpc401c0d
.Lpc401be4:
    cmp    rsi,0x4
    je     .Lpc402266
    cmp    rsi,0x8
    jne    .Lpc402279
    cmp    rcx,0x8
    jb     .Lpc40236a
    mov    rax,QWORD PTR [rdi]
    mov    QWORD PTR [rdx],rax
    jmp    .Lpc40237f
.Lpc401c0d:
    test   rsi,rsi
    je     .Lpc40237f
    mov    QWORD PTR [rsp],rcx
    mov    r15b,bpl
    lea    rcx,[r15*8+0x8]
    mov    r10,0xffffffffffffffff
    mov    QWORD PTR [rsp+0x20],rcx
    shl    r10,cl
    lea    rax,[r8-0x8]
    cmp    rax,0x38
    ja     .Lpc401f6a
    movabs rcx,0x100000001000101
    bt     rcx,rax
    jae    .Lpc401f6a
.Lpc401c56:
    lea    rax,[rsi-0x8]
    mov    QWORD PTR [rsp+0x10],rax
    lea    rax,[rsi-0x4]
    mov    QWORD PTR [rsp+0x8],rax
    lea    rax,[rsi-0x2]
    mov    QWORD PTR [rsp+0x18],rax
    movq   xmm0,r11
    movq   xmm1,r12
    not    r10
    mov    QWORD PTR [rsp+0x28],r10
    movq   xmm2,r14
    mov    rbx,QWORD PTR [rsp]
    lea    r11,[rbx-0x2]
    xor    r14d,r14d
    xor    r15d,r15d
    mov    rbp,QWORD PTR [rsp+0x80]
    jmp    .Lpc401cc1
.Lpc401ca0:
    test   cl,cl
    jne    .Lpc40236a
.Lpc401ca8:
    mov    WORD PTR [rdx+r14*1],ax
    mov    eax,0x2
    add    r14,rax
    add    r15,r9
    cmp    r15,rsi
    jae    .Lpc40237f
.Lpc401cc1:
    cmp    r8,0xf
    jle    .Lpc401d20
    cmp    r8,0x10
    je     .Lpc401d37
    cmp    r8,0x20
    je     .Lpc401d6a
    cmp    r8,0x40
    jne    .Lpc401dd1
    xor    eax,eax
    cmp    rsi,0x8
    jb     .Lpc402381
    cmp    r15,QWORD PTR [rsp+0x10]
    ja     .Lpc402381
    mov    rcx,QWORD PTR [rdi+r15*1]
    bswap  rcx
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,rcx
    movq   r10,xmm3
    test   rbp,rbp
    jne    .Lpc401e00
    jmp    .Lpc401e50
    nop    WORD PTR [rax+rax*1+0x0]
.Lpc401d20:
    cmp    r8,0xffffffffffffffe0
    je     .Lpc401da0
    cmp    r8,0x8
    jne    .Lpc401dd1
    movzx  ecx,BYTE PTR [rdi+r15*1]
    jmp    .Lpc401d8a
.Lpc401d37:
    xor    eax,eax
    cmp    rsi,0x1
    je     .Lpc402381
    cmp    r15,QWORD PTR [rsp+0x18]
    ja     .Lpc402381
    movzx  eax,WORD PTR [rdi+r15*1]
    rol    ax,0x8
    cmp    QWORD PTR [rsp+0x70],0x0
    movzx  eax,ax
    movsx  rcx,ax
    cmovne rcx,rax
    jmp    .Lpc401d8a
.Lpc401d6a:
    xor    eax,eax
    cmp    rsi,0x4
    jb     .Lpc402381
    cmp    r15,QWORD PTR [rsp+0x8]
    ja     .Lpc402381
    mov    eax,DWORD PTR [rdi+r15*1]
    bswap  eax
    movsxd rcx,eax
.Lpc401d8a:
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,ecx
    movq   r10,xmm3
    test   rbp,rbp
    jne    .Lpc401e00
    jmp    .Lpc401e50
.Lpc401da0:
    xor    eax,eax
    cmp    rsi,0x4
    jb     .Lpc402381
    cmp    r15,QWORD PTR [rsp+0x8]
    ja     .Lpc402381
    mov    ecx,DWORD PTR [rdi+r15*1]
    bswap  ecx
    movd   xmm3,ecx
    cvtss2sd xmm3,xmm3
    movq   r10,xmm3
    test   rbp,rbp
    jne    .Lpc401e00
    jmp    .Lpc401e50
.Lpc401dd1:
    xor    eax,eax
    cmp    rsi,0x8
    jb     .Lpc402381
    cmp    r15,QWORD PTR [rsp+0x10]
    ja     .Lpc402381
    mov    r10,QWORD PTR [rdi+r15*1]
    bswap  r10
    xor    ecx,ecx
    test   rbp,rbp
    je     .Lpc401e50
    cs nop WORD PTR [rax+rax*1+0x0]
.Lpc401e00:
    mov    rax,QWORD PTR [rsp+0x90]
    cmp    rcx,QWORD PTR [rsp+0x88]
    jne    .Lpc401e50
.Lpc401e12:
    cmp    r8,0x8
    jne    .Lpc401ee0
.Lpc401e1c:
    cmp    r14,rbx
    jae    .Lpc40236a
    mov    BYTE PTR [rdx+r14*1],al
    mov    eax,0x1
    add    r14,rax
    add    r15,r9
    cmp    r15,rsi
    jb     .Lpc401cc1
    jmp    .Lpc40237f
    data16 data16 data16 data16 cs nop WORD PTR [rax+rax*1+0x0]
.Lpc401e50:
    movq   xmm3,r10
    cmp    QWORD PTR [rsp+0x70],0x0
    je     .Lpc401ec3
    mulsd  xmm3,xmm0
    addsd  xmm3,xmm1
    movq   r12,xmm3
    mov    r10,r12
    shr    r10,0x34
    mov    ecx,r10d
    and    ecx,0x7ff
    cmp    rcx,0x7ff
    je     .Lpc401f0b
    mov    eax,0x0
    cmp    ecx,0x3ff
    jb     .Lpc401e12
    mov    rbp,r13
    mov    rax,r12
    movabs r13,0xfffffffffffff
    and    rax,r13
    add    r13,rax
    inc    r13
    cmp    ecx,0x433
    ja     .Lpc401f12
    mov    cl,0x33
    sub    cl,r10b
    shr    r13,cl
    jmp    .Lpc401f23
.Lpc401ec3:
    subsd  xmm3,xmm1
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm0
    cvtsd2si rax,xmm3
    cmp    r8,0x8
    je     .Lpc401e1c
    xchg   ax,ax
.Lpc401ee0:
    cmp    rbx,0x2
    setb   r10b
    cmp    r14,r11
    seta   cl
    or     cl,r10b
    test   r13,r13
    je     .Lpc401ca0
    test   cl,cl
    jne    .Lpc40236a
    rol    ax,0x8
    jmp    .Lpc401ca8
.Lpc401f0b:
    xor    eax,eax
    jmp    .Lpc401e12
.Lpc401f12:
    add    rcx,0xfffffffffffffbcd
    cmp    rcx,QWORD PTR [rsp+0x20]
    jae    .Lpc401f4e
    shl    r13,cl
.Lpc401f23:
    mov    eax,r13d
    neg    eax
    test   r12,r12
    cmovns eax,r13d
    and    eax,DWORD PTR [rsp+0x28]
    mov    rbx,QWORD PTR [rsp]
    mov    r13,rbp
    mov    rbp,QWORD PTR [rsp+0x80]
    cmp    r8,0x8
    je     .Lpc401e1c
    jmp    .Lpc401ee0
.Lpc401f4e:
    xor    eax,eax
    mov    r13,rbp
    mov    rbp,QWORD PTR [rsp+0x80]
    cmp    r8,0x8
    je     .Lpc401e1c
    jmp    .Lpc401ee0
.Lpc401f6a:
    cmp    r8,0xffffffffffffffe0
    je     .Lpc401c56
    cmp    r8,0xffffffffffffffc0
    jne    .Lpc40236a
    jmp    .Lpc401c56
.Lpc401f83:
    mov    r10,rsi
    and    r10,0xfffffffffffffff0
    je     .Lpc4021c0
    movq   xmm0,r12
    movq   xmm1,r11
    xor    r8d,r8d
    movsd  xmm2,QWORD PTR [rip+.Lfits_scale]
    mov    r11,rcx
    mov    rbx,rsi
    xor    r9d,r9d
    jmp    .Lpc401fe8
.Lpc401fb0:
    shl    rax,0x30
    shl    r14,0x20
    or     r14,rax
    shl    r15d,0x10
    or     r15,r14
    or     r12,r15
    bswap  r12
    mov    r14,r12
.Lpc401fcb:
    mov    QWORD PTR [rdx+r9*1],r14
    add    r8,0x10
    add    r9,0x8
    cmp    r8,r10
    mov    r12,QWORD PTR [rsp+0x98]
    jae    .Lpc4021c6
.Lpc401fe8:
    sub    rbx,0x10
    setb   r14b
    sub    r11,0x8
    setb   bpl
    xor    eax,eax
    cmp    r8,rsi
    ja     .Lpc402381
    test   r14b,r14b
    jne    .Lpc402381
    cmp    r9,rcx
    ja     .Lpc402381
    test   bpl,bpl
    jne    .Lpc402381
    mov    eax,DWORD PTR [rdi+r8*1]
    bswap  eax
    movd   xmm3,eax
    cvtss2sd xmm3,xmm3
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si rax,xmm3
    mov    ebp,DWORD PTR [rdi+r8*1+0x4]
    movzx  eax,ax
    bswap  ebp
    movd   xmm3,ebp
    cvtss2sd xmm3,xmm3
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r14,xmm3
    movzx  r14d,r14w
    mov    ebp,DWORD PTR [rdi+r8*1+0x8]
    bswap  ebp
    movd   xmm3,ebp
    cvtss2sd xmm3,xmm3
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r15,xmm3
    movzx  r15d,r15w
    mov    ebp,DWORD PTR [rdi+r8*1+0xc]
    bswap  ebp
    movd   xmm3,ebp
    cvtss2sd xmm3,xmm3
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r12,xmm3
    movzx  r12d,r12w
    test   r13,r13
    jne    .Lpc401fb0
    shl    r12,0x30
    shl    r15,0x20
    or     r15,r12
    shl    r14d,0x10
    or     r14,r15
    or     r14,rax
    jmp    .Lpc401fcb
.Lpc4020cf:
    xor    r10d,r10d
.Lpc4020d2:
    mov    rax,rsi
    shr    rax,1
    mov    r8,rcx
    shr    r8,1
    cmp    rax,r8
    seta   al
    or     al,sil
    test   r13,r13
    je     .Lpc402158
    test   al,0x1
    jne    .Lpc40236a
    test   rsi,rsi
    je     .Lpc40237f
    xor    eax,eax
    cmp    rsi,0x1
    je     .Lpc402381
    cmp    rcx,0x2
    jb     .Lpc402381
    movzx  r8d,r10w
    shr    r8d,0x8
    add    rcx,0xfffffffffffffffe
    lea    rax,[rsi-0x2]
    cmp    rax,rcx
    cmovb  rcx,rax
    xor    r9d,r9d
.Lpc40212d:
    cmp    r9,rcx
    setbe  al
    ja     .Lpc402381
    movzx  r10d,WORD PTR [rdi+r9*1]
    xor    r10w,r8w
    mov    WORD PTR [rdx+r9*1],r10w
    lea    r10,[r9+0x2]
    mov    r9,r10
    cmp    r10,rsi
    jb     .Lpc40212d
    jmp    .Lpc402381
.Lpc402158:
    test   al,0x1
    jne    .Lpc40236a
    test   rsi,rsi
    je     .Lpc40237f
    xor    eax,eax
    cmp    rsi,0x1
    je     .Lpc402381
    cmp    rcx,0x2
    jb     .Lpc402381
    add    rcx,0xfffffffffffffffe
    lea    rax,[rsi-0x2]
    cmp    rax,rcx
    cmovb  rcx,rax
    xor    r8d,r8d
.Lpc402191:
    cmp    r8,rcx
    setbe  al
    ja     .Lpc402381
    movzx  r9d,WORD PTR [rdi+r8*1]
    rol    r9w,0x8
    xor    r9d,r10d
    mov    WORD PTR [rdx+r8*1],r9w
    lea    r9,[r8+0x2]
    mov    r8,r9
    cmp    r9,rsi
    jb     .Lpc402191
    jmp    .Lpc402381
.Lpc4021c0:
    xor    r9d,r9d
    xor    r8d,r8d
.Lpc4021c6:
    mov    al,0x1
    cmp    r8,rsi
    jae    .Lpc402381
    cmp    rsi,0x4
    jb     .Lpc40236a
    lea    r10,[rsi-0x4]
    lea    r11,[rcx-0x2]
    movq   xmm0,r12
    movsd  xmm1,QWORD PTR [rsp+0xa0]
    movsd  xmm2,QWORD PTR [rip+.Lfits_scale]
    jmp    .Lpc402219
.Lpc4021fb:
    test   bl,bl
    jne    .Lpc40236a
.Lpc402203:
    mov    WORD PTR [rdx+r9*1],r14w
    add    r8,0x4
    add    r9,0x2
    cmp    r8,rsi
    jae    .Lpc402381
.Lpc402219:
    cmp    r8,r10
    ja     .Lpc40236a
    cmp    rcx,0x2
    setb   bpl
    cmp    r9,r11
    seta   bl
    or     bl,bpl
    mov    ebp,DWORD PTR [rdi+r8*1]
    bswap  ebp
    movd   xmm3,ebp
    cvtss2sd xmm3,xmm3
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r14,xmm3
    test   r13,r13
    je     .Lpc4021fb
    test   bl,bl
    jne    .Lpc40236a
    rol    r14w,0x8
    jmp    .Lpc402203
.Lpc402266:
    cmp    rcx,0x4
    jb     .Lpc40236a
    mov    eax,DWORD PTR [rdi]
    mov    DWORD PTR [rdx],eax
    jmp    .Lpc40237f
.Lpc402279:
    cmp    rsi,rcx
    ja     .Lpc40236a
    lea    rax,[rcx+rsi*1]
    dec    rax
    cmp    rax,rsi
    setae  r8b
    mov    r9,rdx
    sub    r9,rdi
    lea    r10,[r9+rcx*1]
    dec    r10
    cmp    r10,rax
    setae  al
    test   r8b,al
    jne    .Lpc40236e
    xor    bl,0x1
    jne    .Lpc40236e
    mov    al,0x1
    test   rsi,rsi
    je     .Lpc402381
    test   rcx,rcx
    je     .Lpc40236a
    movzx  r8d,BYTE PTR [rdi]
    mov    BYTE PTR [rdx],r8b
    cmp    rsi,0x1
    je     .Lpc402381
    lea    r8,[rcx-0x1]
    lea    rax,[rsi-0x2]
    cmp    r8,rax
    cmovb  rax,r8
    inc    rax
    mov    r8d,0x1
    cmp    rax,0x11
    jb     .Lpc40234d
    cmp    r9,0xf
    jbe    .Lpc40234d
    mov    r8d,eax
    and    r8d,0xf
    mov    r10d,0x10
    cmovne r10,r8
    mov    r9,rax
    sub    r9,r10
    neg    r10
    lea    r8,[rax+r10*1]
    inc    r8
    xor    eax,eax
.Lpc402321:
    movupd xmm0,XMMWORD PTR [rdi+rax*1+0x1]
    movupd XMMWORD PTR [rdx+rax*1+0x1],xmm0
    add    rax,0x10
    cmp    r9,rax
    jne    .Lpc402321
    jmp    .Lpc40234d
.Lpc402338:
    movzx  r9d,BYTE PTR [rdi+r8*1]
    mov    BYTE PTR [rdx+r8*1],r9b
    lea    r9,[r8+0x1]
    mov    r8,r9
    cmp    rsi,r9
    je     .Lpc402381
.Lpc40234d:
    cmp    rcx,r8
    setne  al
    jne    .Lpc402338
    jmp    .Lpc402381
.Lpc402357:
    mov    r12,r11
    xor    r8d,r8d
.Lpc40235d:
    mov    al,0x1
    cmp    r8,rsi
    jae    .Lpc402381
    cmp    rsi,0x2
    jae    .Lpc402390
.Lpc40236a:
    xor    eax,eax
    jmp    .Lpc402381
.Lpc40236e:
    mov    rax,rdi
    mov    rdi,rdx
    mov    rdx,rsi
    mov    rsi,rax
    call   fits_quad_copy_disjoint
.Lpc40237f:
    mov    al,0x1
.Lpc402381:
    add    rsp,0x38
    pop    rbx
    pop    r12
    pop    r13
    pop    r14
    pop    r15
    pop    rbp
    ret
.Lpc402390:
    lea    r9,[rsi-0x2]
    lea    r10,[rcx-0x2]
    movsd  xmm0,QWORD PTR [rsp+0x98]
    movq   xmm1,r12
    movsd  xmm2,QWORD PTR [rip+.Lfits_scale]
    jmp    .Lpc4023c2
.Lpc4023b0:
    test   bl,bl
    jne    .Lpc40236a
    mov    WORD PTR [rdx+r8*1],r11w
    add    r8,0x2
    cmp    r8,rsi
    jae    .Lpc402381
.Lpc4023c2:
    cmp    r8,r9
    ja     .Lpc40236a
    cmp    rcx,0x2
    setb   r11b
    movzx  ebp,WORD PTR [rdi+r8*1]
    rol    bp,0x8
    cmp    r8,r10
    seta   bl
    or     bl,r11b
    movsx  r11d,bp
    xorps  xmm3,xmm3
    cvtsi2sd xmm3,r11d
    subsd  xmm3,xmm0
    mulsd  xmm3,xmm2
    mulsd  xmm3,xmm1
    cvtsd2si r11,xmm3
    test   r13,r13
    je     .Lpc4023b0
    test   bl,bl
    jne    .Lpc40236a
    rol    r11w,0x8
    mov    WORD PTR [rdx+r8*1],r11w
    add    r8,0x2
    cmp    r8,rsi
    jb     .Lpc4023c2
    jmp    .Lpc402381
.size vive_fits_decode_row,.-vive_fits_decode_row
.section .rodata
.p2align 3
.Lfits_scale:
    .double 65535.0
.section .note.GNU-stack,"",@progbits
