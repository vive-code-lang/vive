	.text
	.file	"addr.c"
	.globl	late_borrow                     # -- Begin function late_borrow
	.p2align	4, 0x90
	.type	late_borrow,@function
late_borrow:                            # @late_borrow
	.cfi_startproc
# %bb.0:
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$16, %rsp
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	testq	%rdi, %rdi
	jle	.LBB0_1
# %bb.3:
	movq	%rdi, %rbx
	xorl	%r15d, %r15d
	xorl	%r14d, %r14d
	.p2align	4, 0x90
.LBB0_4:                                # =>This Inner Loop Header: Depth=1
	movq	%r15, %rax
	imulq	%r15, %rax
	addq	%rax, %r14
	callq	tick@PLT
	incq	%r15
	cmpq	%r15, %rbx
	jne	.LBB0_4
	jmp	.LBB0_2
.LBB0_1:
	xorl	%r14d, %r14d
.LBB0_2:
	movq	%r14, 8(%rsp)
	leaq	8(%rsp), %rdi
	callq	observe@PLT
	movq	8(%rsp), %rax
	addq	$16, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end0:
	.size	late_borrow, .Lfunc_end0-late_borrow
	.cfi_endproc
                                        # -- End function
	.globl	early_escape                    # -- Begin function early_escape
	.p2align	4, 0x90
	.type	early_escape,@function
early_escape:                           # @early_escape
	.cfi_startproc
# %bb.0:
	pushq	%r14
	.cfi_def_cfa_offset 16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	pushq	%rax
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -24
	.cfi_offset %r14, -16
	movq	%rdi, %rbx
	movq	$0, (%rsp)
	movq	%rsp, %rdi
	callq	observe@PLT
	testq	%rbx, %rbx
	jle	.LBB1_3
# %bb.1:
	xorl	%r14d, %r14d
	.p2align	4, 0x90
.LBB1_2:                                # =>This Inner Loop Header: Depth=1
	movq	%r14, %rax
	imulq	%r14, %rax
	addq	%rax, (%rsp)
	callq	tick@PLT
	incq	%r14
	cmpq	%r14, %rbx
	jne	.LBB1_2
.LBB1_3:
	movq	(%rsp), %rax
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end1:
	.size	early_escape, .Lfunc_end1-early_escape
	.cfi_endproc
                                        # -- End function
	.globl	early_noescape                  # -- Begin function early_noescape
	.p2align	4, 0x90
	.type	early_noescape,@function
early_noescape:                         # @early_noescape
	.cfi_startproc
# %bb.0:
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	subq	$16, %rsp
	.cfi_def_cfa_offset 48
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdi, %rbx
	movq	$0, 8(%rsp)
	leaq	8(%rsp), %rdi
	callq	observe_ne@PLT
	movq	8(%rsp), %r14
	testq	%rbx, %rbx
	jle	.LBB2_3
# %bb.1:
	xorl	%r15d, %r15d
	.p2align	4, 0x90
.LBB2_2:                                # =>This Inner Loop Header: Depth=1
	movq	%r15, %rax
	imulq	%r15, %rax
	addq	%rax, %r14
	callq	tick@PLT
	incq	%r15
	cmpq	%r15, %rbx
	jne	.LBB2_2
.LBB2_3:
	movq	%r14, %rax
	addq	$16, %rsp
	.cfi_def_cfa_offset 32
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end2:
	.size	early_noescape, .Lfunc_end2-early_noescape
	.cfi_endproc
                                        # -- End function
	.ident	"clang version 18.1.8"
	.section	".note.GNU-stack","",@progbits
	.addrsig
