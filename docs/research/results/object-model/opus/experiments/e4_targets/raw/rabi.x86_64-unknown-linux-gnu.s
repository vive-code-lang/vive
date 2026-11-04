	.file	"rabi.4133edca543fdc9-cgu.0"
	.section	.text._RNvCslGUle9wI8n_4rabi5r_ref,"ax",@progbits
	.globl	_RNvCslGUle9wI8n_4rabi5r_ref
	.p2align	4
	.type	_RNvCslGUle9wI8n_4rabi5r_ref,@function
_RNvCslGUle9wI8n_4rabi5r_ref:
	.cfi_startproc
	movq	(%rsi), %rax
	addq	(%rdi), %rax
	retq
.Lfunc_end0:
	.size	_RNvCslGUle9wI8n_4rabi5r_ref, .Lfunc_end0-_RNvCslGUle9wI8n_4rabi5r_ref
	.cfi_endproc

	.section	.text._RNvCslGUle9wI8n_4rabi8r_make24,"ax",@progbits
	.globl	_RNvCslGUle9wI8n_4rabi8r_make24
	.p2align	4
	.type	_RNvCslGUle9wI8n_4rabi8r_make24,@function
_RNvCslGUle9wI8n_4rabi8r_make24:
	.cfi_startproc
	movq	%rdi, %rax
	leaq	1(%rsi), %rcx
	movq	%rsi, (%rdi)
	addq	$2, %rsi
	movq	%rcx, 8(%rdi)
	movq	%rsi, 16(%rdi)
	retq
.Lfunc_end1:
	.size	_RNvCslGUle9wI8n_4rabi8r_make24, .Lfunc_end1-_RNvCslGUle9wI8n_4rabi8r_make24
	.cfi_endproc

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take16,"ax",@progbits
	.globl	_RNvCslGUle9wI8n_4rabi8r_take16
	.p2align	4
	.type	_RNvCslGUle9wI8n_4rabi8r_take16,@function
_RNvCslGUle9wI8n_4rabi8r_take16:
	.cfi_startproc
	leaq	(%rdi,%rsi), %rax
	retq
.Lfunc_end2:
	.size	_RNvCslGUle9wI8n_4rabi8r_take16, .Lfunc_end2-_RNvCslGUle9wI8n_4rabi8r_take16
	.cfi_endproc

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take24,"ax",@progbits
	.globl	_RNvCslGUle9wI8n_4rabi8r_take24
	.p2align	4
	.type	_RNvCslGUle9wI8n_4rabi8r_take24,@function
_RNvCslGUle9wI8n_4rabi8r_take24:
	.cfi_startproc
	movq	16(%rdi), %rax
	addq	(%rdi), %rax
	retq
.Lfunc_end3:
	.size	_RNvCslGUle9wI8n_4rabi8r_take24, .Lfunc_end3-_RNvCslGUle9wI8n_4rabi8r_take24
	.cfi_endproc

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take64,"ax",@progbits
	.globl	_RNvCslGUle9wI8n_4rabi8r_take64
	.p2align	4
	.type	_RNvCslGUle9wI8n_4rabi8r_take64,@function
_RNvCslGUle9wI8n_4rabi8r_take64:
	.cfi_startproc
	movq	56(%rdi), %rax
	addq	(%rdi), %rax
	retq
.Lfunc_end4:
	.size	_RNvCslGUle9wI8n_4rabi8r_take64, .Lfunc_end4-_RNvCslGUle9wI8n_4rabi8r_take64
	.cfi_endproc

	.section	.text.c_make24,"ax",@progbits
	.globl	c_make24
	.p2align	4
	.type	c_make24,@function
c_make24:
	.cfi_startproc
	movq	%rdi, %rax
	leaq	1(%rsi), %rcx
	movq	%rsi, (%rdi)
	addq	$2, %rsi
	movq	%rcx, 8(%rdi)
	movq	%rsi, 16(%rdi)
	retq
.Lfunc_end5:
	.size	c_make24, .Lfunc_end5-c_make24
	.cfi_endproc

	.section	.text.c_take24,"ax",@progbits
	.globl	c_take24
	.p2align	4
	.type	c_take24,@function
c_take24:
	.cfi_startproc
	movq	24(%rsp), %rax
	addq	8(%rsp), %rax
	retq
.Lfunc_end6:
	.size	c_take24, .Lfunc_end6-c_take24
	.cfi_endproc

	.ident	"rustc version 1.98.0 (88d9e12ae 2026-08-18)"
	.section	".note.GNU-stack","",@progbits
