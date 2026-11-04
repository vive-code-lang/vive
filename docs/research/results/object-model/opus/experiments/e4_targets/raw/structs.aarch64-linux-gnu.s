	.text
	.file	"structs.c"
	.globl	take8                           // -- Begin function take8
	.p2align	2
	.type	take8,@function
take8:                                  // @take8
// %bb.0:
	ret
.Lfunc_end0:
	.size	take8, .Lfunc_end0-take8
                                        // -- End function
	.globl	take16                          // -- Begin function take16
	.p2align	2
	.type	take16,@function
take16:                                 // @take16
// %bb.0:
	add	x0, x0, x1
	ret
.Lfunc_end1:
	.size	take16, .Lfunc_end1-take16
                                        // -- End function
	.globl	take24                          // -- Begin function take24
	.p2align	2
	.type	take24,@function
take24:                                 // @take24
// %bb.0:
	ldr	x8, [x0]
	ldr	x9, [x0, #16]
	add	x0, x9, x8
	ret
.Lfunc_end2:
	.size	take24, .Lfunc_end2-take24
                                        // -- End function
	.globl	take64                          // -- Begin function take64
	.p2align	2
	.type	take64,@function
take64:                                 // @take64
// %bb.0:
	ldr	x8, [x0]
	ldr	x9, [x0, #56]
	add	x0, x9, x8
	ret
.Lfunc_end3:
	.size	take64, .Lfunc_end3-take64
                                        // -- End function
	.globl	take64_cptr                     // -- Begin function take64_cptr
	.p2align	2
	.type	take64_cptr,@function
take64_cptr:                            // @take64_cptr
// %bb.0:
	ldr	x8, [x0]
	ldr	x9, [x0, #56]
	add	x0, x9, x8
	ret
.Lfunc_end4:
	.size	take64_cptr, .Lfunc_end4-take64_cptr
                                        // -- End function
	.globl	make16                          // -- Begin function make16
	.p2align	2
	.type	make16,@function
make16:                                 // @make16
// %bb.0:
	add	x1, x0, #1
	ret
.Lfunc_end5:
	.size	make16, .Lfunc_end5-make16
                                        // -- End function
	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4, 0x0                          // -- Begin function make24
.LCPI6_0:
	.xword	1                               // 0x1
	.xword	2                               // 0x2
	.text
	.globl	make24
	.p2align	2
	.type	make24,@function
make24:                                 // @make24
// %bb.0:
	adrp	x9, .LCPI6_0
	dup	v0.2d, x0
	str	x0, [x8]
	ldr	q1, [x9, :lo12:.LCPI6_0]
	add	v0.2d, v0.2d, v1.2d
	stur	q0, [x8, #8]
	ret
.Lfunc_end6:
	.size	make24, .Lfunc_end6-make24
                                        // -- End function
	.globl	call_twice                      // -- Begin function call_twice
	.p2align	2
	.type	call_twice,@function
call_twice:                             // @call_twice
// %bb.0:
	sub	sp, sp, #160
	stp	x22, x21, [sp, #128]            // 16-byte Folded Spill
	add	x21, x0, #1
	add	x22, x0, #2
	str	x27, [sp, #80]                  // 8-byte Folded Spill
	add	x27, x0, #7
	stp	x26, x25, [sp, #96]             // 16-byte Folded Spill
	add	x25, x0, #5
	add	x26, x0, #6
	stp	x24, x23, [sp, #112]            // 16-byte Folded Spill
	add	x23, x0, #3
	add	x24, x0, #4
	stp	x20, x19, [sp, #144]            // 16-byte Folded Spill
	mov	x19, x0
	stp	x0, x21, [sp]
	mov	x0, sp
	stp	x29, x30, [sp, #64]             // 16-byte Folded Spill
	add	x29, sp, #64
	stp	x22, x23, [sp, #16]
	stp	x24, x25, [sp, #32]
	stp	x26, x27, [sp, #48]
	bl	opaque64
	mov	x20, x0
	mov	x0, sp
	stp	x19, x21, [sp]
	stp	x22, x23, [sp, #16]
	stp	x24, x25, [sp, #32]
	stp	x26, x27, [sp, #48]
	bl	opaque64
	add	x0, x0, x20
	ldp	x20, x19, [sp, #144]            // 16-byte Folded Reload
	ldp	x22, x21, [sp, #128]            // 16-byte Folded Reload
	ldr	x27, [sp, #80]                  // 8-byte Folded Reload
	ldp	x24, x23, [sp, #112]            // 16-byte Folded Reload
	ldp	x26, x25, [sp, #96]             // 16-byte Folded Reload
	ldp	x29, x30, [sp, #64]             // 16-byte Folded Reload
	add	sp, sp, #160
	ret
.Lfunc_end7:
	.size	call_twice, .Lfunc_end7-call_twice
                                        // -- End function
	.ident	"clang version 18.1.8"
	.section	".note.GNU-stack","",@progbits
	.addrsig
