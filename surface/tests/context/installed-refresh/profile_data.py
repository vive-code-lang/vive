"""Candidate captured trusted policy literals; never supplied in a request.

Root must review/freeze this module and the worker in the bootstrap's approved
profile before execution. This is not an independent build-equivalence proof.
"""
PROFILE = 'captured-source-provider-bridge-regular-io-r3/1'
WORKER = 'surface.tools.worker'
POLICY = 'surface.tools.profile_data'
NAMESPACES = ('surface', 'surface.tools')
COMPILER_REVISION = '79efa1e62c6565ee73287b276a642b760d650aec'
ARTIFACT_BLOB = '720751b17e2af30bb204c480952f007eec9962aa'
ARTIFACT_BYTES = 37839408
RECORD_BLOB = '94f750fb6cdd88930206e962e282fb6b2fd83474'
BUILD_REVISION = '540c6c0c66f4e9baa93104aa3425f636ea90939b'
BUILD_CORE_TREE = 'babafb062254710ec3592f853e8a8a4b1271777b'
NORMAL_SOURCE_PROFILE = 'readonly-bytes'
CAPTURE_MEMBERS = 38
CAPTURE_MAX_MEMBERS = 64
CAPTURE_MAX_BYTES = 2 * 1024 * 1024
MAX_RECORD_BYTES = 1024 * 1024
LIMITS = dict(max_bindings=32, max_walk_entries=8192, provider_files=128,
              provider_bytes=4 * 1024 * 1024, query_stdout=32 * 1024 * 1024,
              query_stderr=64 * 1024, query_seconds=120)

# Exact 34-member inventory at79efa; 31 objects retain their80f26 approvals.
# No request can replace these objects or approve another query artifact.
COMPILER_OBJECTS = {
    'surface.compiler': 'a8d450c0d1c34caf2a600d6556b68f81a1f2f49e',
    'surface.compiler.authored_sites': '7d2713c14c190aab986b9340b53ec8077a9cac11',
    'surface.compiler.byte_calls': 'f54b5449618a05574fd49653601d19ef77312fe7',
    'surface.compiler.checking': 'a405c68362bc44b03bc39174d07c6c23ee6706fe',
    'surface.compiler.core_calls': 'df857845462ee2a17d02ea52fa13259712f53d44',
    'surface.compiler.core_instances': '78fe3c38f97eb5c787619733a7ff87bf93fc8879',
    'surface.compiler.count_iteration': '7330ff15930200ec119d323b7156f3ea315b06d0',
    'surface.compiler.custody_facts': '779bb548f6039262706d11e7dc769b8ba7574458',
    'surface.compiler.declarations': '8707e054366766cc885591d2a8056e9dfc9a1771',
    'surface.compiler.failure_scopes': '37ab427acc384980cc06998474b5cdc2b5632ca3',
    'surface.compiler.host_schemas': '3aeb226636419b94dc99189e557b599691469700',
    'surface.compiler.host_views': '29fce5d0ca92e8ea44661bbafe5d7974003fa22e',
    'surface.compiler.inference': 'cf7db6ddb44ed7d361f18238c33b239e50362ead',
    'surface.compiler.model': 'deb7e40240680767f083cfdbdff5c412e4edfc70',
    'surface.compiler.modules': 'f1d6ac9eec23eaf5a6c98fd721996cd90f5c0329',
    'surface.compiler.operation_bodies': '4a47b1ccf82f75b31e3780bc4c64515651fb5a58',
    'surface.compiler.operation_body_units': '7be28c3ba49c5c596d9362809cf610795e9ef5b2',
    'surface.compiler.operation_branches': 'dcc19afe3af8db2c08250097d759f21970c4cfd5',
    'surface.compiler.operation_calls': '8c080a86257f3844a1702d5508cd3bb0bed86f2f',
    'surface.compiler.operation_emission': '0eb8ef2ac4ef5cccf578d2c992c589b86bcfc19d',
    'surface.compiler.operation_forwarding': '4364705fffc7a65d95e3718918505dcfa1de3ead',
    'surface.compiler.operation_lexical_source': 'b84b5656ca5363eb2fc8ce0a033ac782f0b061aa',
    'surface.compiler.operation_lexical_units': '41cdf3fcb09cad3440809630e7da1127f715e679',
    'surface.compiler.operation_literals': '349db128bc1b4739676bb802acee0ba53856c2da',
    'surface.compiler.operation_source': 'fc45b9b2d54541c2ff44b3e187db277a3ebfb54b',
    'surface.compiler.operation_trees': '6a7a7c423cafb05c76f0ee883a71c7424e1ee5af',
    'surface.compiler.operation_units': '948bc82f837b10fb7aaaa919bdc903f3321aee2d',
    'surface.compiler.ownership': 'a03387ee7f4bdad5826793582e96d3055a15a828',
    'surface.compiler.parser': '2410eaecd8943e5901de8abbe5ed6508cec9aac8',
    'surface.compiler.pattern_bindings': '7e091331d2715ed3dc46ad308a349f3b0df36b53',
    'surface.compiler.profiles': '177b9ac8551f4104ca02d94d08c6c7e8df17fae7',
    'surface.compiler.projection_catalog': '060b7fa783049ced46c896393aa714b547c6982c',
    'surface.compiler.readonly_views': '1e04a6f49d3b993c19b835a7b3036ed95d33929c',
    'surface.compiler.terminal_tails': '88b6cf5803e97734fc9e43c5b2230da046884c97',
}
QUERY_OBJECTS = {
    'surface.tools.sealed_query': '091972361b7212cff22eff0493656db08f156a5f',
    'surface.tools.checked_snapshot': '369cd54e2a03c70c76e0c042903d10fd2382ac05',
}
