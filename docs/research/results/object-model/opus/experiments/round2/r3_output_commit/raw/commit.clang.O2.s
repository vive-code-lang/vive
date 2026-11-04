	.text
	.file	"commit.c"
	.globl	add_carried                     # -- Begin function add_carried
	.p2align	4, 0x90
	.type	add_carried,@function
add_carried:                            # @add_carried
# %bb.0:
	xorl	%edx, %edx
	addq	%rsi, %rdi
	cmovaeq	%rdi, %rdx
	setae	%al
	retq
.Lfunc_end0:
	.size	add_carried, .Lfunc_end0-add_carried
                                        # -- End function
	.globl	add_wrapping                    # -- Begin function add_wrapping
	.p2align	4, 0x90
	.type	add_wrapping,@function
add_wrapping:                           # @add_wrapping
# %bb.0:
	leaq	(%rdi,%rsi), %rax
	retq
.Lfunc_end1:
	.size	add_wrapping, .Lfunc_end1-add_wrapping
                                        # -- End function
	.globl	main                            # -- Begin function main
	.p2align	4, 0x90
	.type	main,@function
main:                                   # @main
# %bb.0:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%rbx
	subq	$24, %rsp
	movq	%fs:40, %rax
	movq	%rax, 16(%rsp)
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	w_late(%rip), %rbp
	leaq	8(%rsp), %rcx
	movl	$1, %esi
	movl	$2, %edx
	movq	%rbp, %rdi
	callq	export_staged
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	leaq	.L.str.9(%rip), %rbx
	leaq	.L.str(%rip), %r14
	leaq	.L.str.1(%rip), %r15
	leaq	.L.str.2(%rip), %r12
	movq	%rbx, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	movq	%r12, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %edx
	movq	%rbp, %rdi
	movq	$-1, %rsi
	callq	export_staged
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	leaq	.L.str.3(%rip), %rcx
	movq	%rbx, %rdi
	movq	%r14, %rsi
	movq	%r15, %rdx
	movq	%rcx, %r15
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %esi
	movl	$2, %edx
	movq	%rbp, %rdi
	callq	export_forwarded
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	leaq	.L.str.4(%rip), %r13
	movq	%rbx, %rdi
	movq	%r14, %rsi
	movq	%r13, %rdx
	movq	%r12, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %edx
	movq	%rbp, %rdi
	movq	$-1, %rsi
	callq	export_forwarded
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	movq	%rbx, %rdi
	movq	%r14, %rsi
	movq	%r13, %rdx
	movq	%r15, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	w_early(%rip), %r14
	leaq	8(%rsp), %rcx
	movl	$1, %esi
	movl	$2, %edx
	movq	%r14, %rdi
	callq	export_staged
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	leaq	.L.str.5(%rip), %rbp
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	leaq	.L.str.1(%rip), %rdx
	movq	%r12, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %edx
	movq	%r14, %rdi
	movq	$-1, %rsi
	callq	export_staged
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	leaq	.L.str.1(%rip), %rdx
	movq	%r15, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %esi
	movl	$2, %edx
	movq	%r14, %rdi
	callq	export_forwarded
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	movq	%r12, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movq	$57005, 8(%rsp)                 # imm = 0xDEAD
	leaq	8(%rsp), %rcx
	movl	$1, %edx
	movq	%r14, %rdi
	movq	$-1, %rsi
	callq	export_forwarded
	movzbl	%al, %r8d
	movq	8(%rsp), %r9
	movq	%rbx, %rdi
	movq	%rbp, %rsi
	movq	%r13, %rdx
	movq	%r15, %rcx
	xorl	%eax, %eax
	callq	printf@PLT
	movl	$1, %edi
	movl	$2, %esi
	callq	add_carried
	movl	%eax, %ebx
	movq	%rdx, %r14
	movl	$1, %esi
	movq	$-1, %rdi
	callq	add_carried
	movl	%eax, %ebp
	movq	%rdx, %r15
	andb	$1, %bl
	movzbl	%bl, %esi
	leaq	.L.str.6(%rip), %rdi
	movq	%r14, %rdx
	xorl	%eax, %eax
	callq	printf@PLT
	andb	$1, %bpl
	movzbl	%bpl, %esi
	leaq	.L.str.7(%rip), %rdi
	movq	%r15, %rdx
	xorl	%eax, %eax
	callq	printf@PLT
	movl	$1, %esi
	movq	$-1, %rdi
	callq	add_wrapping
	leaq	.L.str.8(%rip), %rdi
	movq	%rax, %rsi
	xorl	%eax, %eax
	callq	printf@PLT
	movq	%fs:40, %rax
	cmpq	16(%rsp), %rax
	jne	.LBB2_2
# %bb.1:
	xorl	%eax, %eax
	addq	$24, %rsp
	popq	%rbx
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.LBB2_2:
	callq	__stack_chk_fail@PLT
.Lfunc_end2:
	.size	main, .Lfunc_end2-main
                                        # -- End function
	.p2align	4, 0x90                         # -- Begin function w_late
	.type	w_late,@function
w_late:                                 # @w_late
# %bb.0:
	addq	%rsi, %rdi
	setb	%al
	jb	.LBB3_2
# %bb.1:
	movq	%rdi, (%rdx)
.LBB3_2:
	xorb	$1, %al
	retq
.Lfunc_end3:
	.size	w_late, .Lfunc_end3-w_late
                                        # -- End function
	.p2align	4, 0x90                         # -- Begin function w_early
	.type	w_early,@function
w_early:                                # @w_early
# %bb.0:
	addq	%rdi, %rsi
	movq	%rsi, (%rdx)
	cmpq	%rdi, %rsi
	setae	%al
	retq
.Lfunc_end4:
	.size	w_early, .Lfunc_end4-w_early
                                        # -- End function
	.p2align	4, 0x90                         # -- Begin function export_forwarded
	.type	export_forwarded,@function
export_forwarded:                       # @export_forwarded
# %bb.0:
	movq	%rdi, %rax
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	jmpq	*%rax                           # TAILCALL
.Lfunc_end5:
	.size	export_forwarded, .Lfunc_end5-export_forwarded
                                        # -- End function
	.p2align	4, 0x90                         # -- Begin function export_staged
	.type	export_staged,@function
export_staged:                          # @export_staged
# %bb.0:
	pushq	%rbx
	subq	$16, %rsp
	movq	%rcx, %rbx
	movq	%rdi, %rax
	movq	%fs:40, %rcx
	movq	%rcx, 8(%rsp)
	movq	%rsp, %rcx
	movq	%rsi, %rdi
	movq	%rdx, %rsi
	movq	%rcx, %rdx
	callq	*%rax
	testb	%al, %al
	je	.LBB6_2
# %bb.1:
	movq	(%rsp), %rcx
	movq	%rcx, (%rbx)
.LBB6_2:
	movq	%fs:40, %rcx
	cmpq	8(%rsp), %rcx
	jne	.LBB6_4
# %bb.3:
	addq	$16, %rsp
	popq	%rbx
	retq
.LBB6_4:
	callq	__stack_chk_fail@PLT
.Lfunc_end6:
	.size	export_staged, .Lfunc_end6-export_staged
                                        # -- End function
	.type	.L.str,@object                  # @.str
	.section	.rodata.str1.1,"aMS",@progbits,1
.L.str:
	.asciz	"late"
	.size	.L.str, 5

	.type	.L.str.1,@object                # @.str.1
.L.str.1:
	.asciz	"staged"
	.size	.L.str.1, 7

	.type	.L.str.2,@object                # @.str.2
.L.str.2:
	.asciz	"1+2"
	.size	.L.str.2, 4

	.type	.L.str.3,@object                # @.str.3
.L.str.3:
	.asciz	"M+1"
	.size	.L.str.3, 4

	.type	.L.str.4,@object                # @.str.4
.L.str.4:
	.asciz	"forwarded"
	.size	.L.str.4, 10

	.type	.L.str.5,@object                # @.str.5
.L.str.5:
	.asciz	"early"
	.size	.L.str.5, 6

	.type	.L.str.6,@object                # @.str.6
.L.str.6:
	.asciz	"carried 1+2 ok=%d value=%llu\n"
	.size	.L.str.6, 30

	.type	.L.str.7,@object                # @.str.7
.L.str.7:
	.asciz	"carried M+1 ok=%d value=%llu\n"
	.size	.L.str.7, 30

	.type	.L.str.8,@object                # @.str.8
.L.str.8:
	.asciz	"wrapping M+1 = %llu\n"
	.size	.L.str.8, 21

	.type	.L.str.9,@object                # @.str.9
.L.str.9:
	.asciz	"%-5s %-9s %s ok=%d result=%llu\n"
	.size	.L.str.9, 32

	.ident	"clang version 18.1.8"
	.section	".note.GNU-stack","",@progbits
	.addrsig
	.addrsig_sym w_late
	.addrsig_sym w_early
	.addrsig_sym __stack_chk_fail
