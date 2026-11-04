	.text
	.file	"structs.c"
	.globl	take8                           # -- Begin function take8
	.p2align	4, 0x90
	.type	take8,@function
take8:                                  # @take8
# %bb.0:
	movq	%rdi, %rax
	retq
.Lfunc_end0:
	.size	take8, .Lfunc_end0-take8
                                        # -- End function
	.globl	take16                          # -- Begin function take16
	.p2align	4, 0x90
	.type	take16,@function
take16:                                 # @take16
# %bb.0:
	leaq	(%rdi,%rsi), %rax
	retq
.Lfunc_end1:
	.size	take16, .Lfunc_end1-take16
                                        # -- End function
	.globl	take24                          # -- Begin function take24
	.p2align	4, 0x90
	.type	take24,@function
take24:                                 # @take24
# %bb.0:
	movq	24(%rsp), %rax
	addq	8(%rsp), %rax
	retq
.Lfunc_end2:
	.size	take24, .Lfunc_end2-take24
                                        # -- End function
	.globl	take64                          # -- Begin function take64
	.p2align	4, 0x90
	.type	take64,@function
take64:                                 # @take64
# %bb.0:
	movq	64(%rsp), %rax
	addq	8(%rsp), %rax
	retq
.Lfunc_end3:
	.size	take64, .Lfunc_end3-take64
                                        # -- End function
	.globl	take64_cptr                     # -- Begin function take64_cptr
	.p2align	4, 0x90
	.type	take64_cptr,@function
take64_cptr:                            # @take64_cptr
# %bb.0:
	movq	56(%rdi), %rax
	addq	(%rdi), %rax
	retq
.Lfunc_end4:
	.size	take64_cptr, .Lfunc_end4-take64_cptr
                                        # -- End function
	.globl	make16                          # -- Begin function make16
	.p2align	4, 0x90
	.type	make16,@function
make16:                                 # @make16
# %bb.0:
	movq	%rdi, %rax
	leaq	1(%rdi), %rdx
	retq
.Lfunc_end5:
	.size	make16, .Lfunc_end5-make16
                                        # -- End function
	.globl	make24                          # -- Begin function make24
	.p2align	4, 0x90
	.type	make24,@function
make24:                                 # @make24
# %bb.0:
	movq	%rdi, %rax
	movq	%rsi, (%rdi)
	leaq	1(%rsi), %rcx
	movq	%rcx, 8(%rdi)
	addq	$2, %rsi
	movq	%rsi, 16(%rdi)
	retq
.Lfunc_end6:
	.size	make24, .Lfunc_end6-make24
                                        # -- End function
	.globl	call_twice                      # -- Begin function call_twice
	.p2align	4, 0x90
	.type	call_twice,@function
call_twice:                             # @call_twice
# %bb.0:
	pushq	%rbx
	subq	$128, %rsp
	movq	%rdi, 64(%rsp)
	leaq	1(%rdi), %rax
	movq	%rax, 72(%rsp)
	leaq	2(%rdi), %rax
	movq	%rax, 80(%rsp)
	leaq	3(%rdi), %rax
	movq	%rax, 88(%rsp)
	leaq	4(%rdi), %rax
	movq	%rax, 96(%rsp)
	leaq	5(%rdi), %rax
	movq	%rax, 104(%rsp)
	leaq	6(%rdi), %rax
	movq	%rax, 112(%rsp)
	addq	$7, %rdi
	movq	%rdi, 120(%rsp)
	movups	64(%rsp), %xmm0
	movups	80(%rsp), %xmm1
	movups	96(%rsp), %xmm2
	movups	112(%rsp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	callq	opaque64@PLT
	movq	%rax, %rbx
	movups	64(%rsp), %xmm0
	movups	80(%rsp), %xmm1
	movups	96(%rsp), %xmm2
	movups	112(%rsp), %xmm3
	movups	%xmm3, 48(%rsp)
	movups	%xmm2, 32(%rsp)
	movups	%xmm1, 16(%rsp)
	movups	%xmm0, (%rsp)
	callq	opaque64@PLT
	addq	%rbx, %rax
	addq	$128, %rsp
	popq	%rbx
	retq
.Lfunc_end7:
	.size	call_twice, .Lfunc_end7-call_twice
                                        # -- End function
	.ident	"clang version 18.1.8"
	.section	".note.GNU-stack","",@progbits
	.addrsig
