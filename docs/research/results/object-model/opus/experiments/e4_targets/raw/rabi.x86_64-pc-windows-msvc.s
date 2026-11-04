	.def	@feat.00;
	.scl	3;
	.type	0;
	.endef
	.globl	@feat.00
@feat.00 = 0
	.file	"rabi.4133edca543fdc9-cgu.0"
	.def	_RNvCslGUle9wI8n_4rabi5r_ref;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,_RNvCslGUle9wI8n_4rabi5r_ref,unique,0
	.globl	_RNvCslGUle9wI8n_4rabi5r_ref
	.p2align	4
_RNvCslGUle9wI8n_4rabi5r_ref:
	movq	(%rdx), %rax
	addq	(%rcx), %rax
	retq

	.def	_RNvCslGUle9wI8n_4rabi8r_make24;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,_RNvCslGUle9wI8n_4rabi8r_make24,unique,1
	.globl	_RNvCslGUle9wI8n_4rabi8r_make24
	.p2align	4
_RNvCslGUle9wI8n_4rabi8r_make24:
	movq	%rcx, %rax
	leaq	1(%rdx), %rcx
	movq	%rdx, (%rax)
	addq	$2, %rdx
	movq	%rcx, 8(%rax)
	movq	%rdx, 16(%rax)
	retq

	.def	_RNvCslGUle9wI8n_4rabi8r_take16;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,_RNvCslGUle9wI8n_4rabi8r_take16,unique,2
	.globl	_RNvCslGUle9wI8n_4rabi8r_take16
	.p2align	4
_RNvCslGUle9wI8n_4rabi8r_take16:
	leaq	(%rcx,%rdx), %rax
	retq

	.def	_RNvCslGUle9wI8n_4rabi8r_take24;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,_RNvCslGUle9wI8n_4rabi8r_take24,unique,3
	.globl	_RNvCslGUle9wI8n_4rabi8r_take24
	.p2align	4
_RNvCslGUle9wI8n_4rabi8r_take24:
	movq	16(%rcx), %rax
	addq	(%rcx), %rax
	retq

	.def	_RNvCslGUle9wI8n_4rabi8r_take64;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,_RNvCslGUle9wI8n_4rabi8r_take64,unique,4
	.globl	_RNvCslGUle9wI8n_4rabi8r_take64
	.p2align	4
_RNvCslGUle9wI8n_4rabi8r_take64:
	movq	56(%rcx), %rax
	addq	(%rcx), %rax
	retq

	.def	c_make24;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,c_make24,unique,5
	.globl	c_make24
	.p2align	4
c_make24:
	movq	%rcx, %rax
	leaq	1(%rdx), %rcx
	movq	%rdx, (%rax)
	addq	$2, %rdx
	movq	%rcx, 8(%rax)
	movq	%rdx, 16(%rax)
	retq

	.def	c_take24;
	.scl	2;
	.type	32;
	.endef
	.section	.text,"xr",one_only,c_take24,unique,6
	.globl	c_take24
	.p2align	4
c_take24:
	movq	16(%rcx), %rax
	addq	(%rcx), %rax
	retq

