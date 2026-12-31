#!/usr/bin/env bash
set -euo pipefail

fail() { printf "%s\n" "$*" >&2; exit 1; }

[[ $# == 4 ]] || fail "usage: $0 COMPILED_AENEAS_LEAN_BACKEND OUTPUT_DIR RESULT_STORE JOBS"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)" || fail 'Cannot resolve the script directory'
. "$here/../tool-versions.env"
backend="$(cd "$1" && pwd)" || fail 'Cannot find the Lean backend checkout'
backend_commit="$(git -C "$backend" rev-parse HEAD)" || fail 'Expected an Aeneas Git checkout'
[[ "$backend_commit" == "$AENEAS_COMMIT" ]] ||
    fail "Unexpected Aeneas backend commit: $backend_commit"
prefix="$(git -C "$backend" rev-parse --show-prefix)" || fail 'Cannot read backend path'
[[ "$prefix" == backends/lean/ ]] || fail 'Pass backends/lean from the pinned Aeneas checkout'
backend_status="$(git -C "$backend" status --porcelain --untracked-files=no)" ||
    fail 'Cannot verify the Aeneas checkout status'
[[ -z "$backend_status" ]] || fail 'Aeneas checkout has tracked modifications'
sha() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
printf '%s  %s\n' "$AENEAS_LAKE_MANIFEST_SHA256" lake-manifest.json |
    (cd "$backend" && sha -c -) || fail 'Aeneas Lean dependency manifest checksum mismatch'

mkdir -p "$2" || fail 'Cannot create the output directory'
out="$(cd "$2" && pwd)" || fail 'Cannot resolve the output directory'
entries="$(ls -A "$out")" || fail 'Cannot list the output directory'
[[ -z "$entries" ]] || fail 'Expected an empty output directory'
lean --version | tee "$out/lean-version.txt" || fail 'Cannot read Lean version'
grep -F "version $LEAN_VERSION," "$out/lean-version.txt" >/dev/null &&
    grep -F "commit $LEAN_COMMIT," "$out/lean-version.txt" >/dev/null ||
    fail 'Lean version or kernel commit does not match'
paths="$(cd "$backend" && unset LEAN_PATH && lake env printenv LEAN_PATH)" ||
    fail 'Cannot resolve pinned backend imports'
export LEAN_PATH="$out:$paths"
mkdir -p "$3" || fail 'Cannot create the result store directory'
store="$(cd "$3" && pwd)" || fail 'Cannot resolve the result store directory'
[[ "$4" =~ ^[1-9][0-9]*$ ]] || fail 'JOBS must be a positive integer'
jobs="$4"
nanoda="$(nanoda_bin --help 2>&1)" || fail 'Cannot run nanoda_bin'
[[ "${nanoda%%$'\n'*}" == "nanoda_bin $NANODA_VERSION" ]] || fail 'Unexpected nanoda_bin version'
identity="$out/tool-identity.txt"
{
    cat "$out/lean-version.txt" &&
    printf '%s\n' "$backend_commit" "$paths" "${nanoda%%$'\n'*}" &&
    sha "$(command -v lean)" "$(command -v leanexport)" "$(command -v nanoda_bin)" &&
    python3 -B "$here/lean-checks.py" libraries "$paths"
} >"$identity" || fail 'Cannot record the tool identity'
compile_modules() {
    python3 -B "$here/lean-checks.py" compile --store "$store" --out "$out" --jobs "$jobs" \
        --identity "$identity" --list "$1" ||
        fail 'Lean module compilation failed'
}
cd "$here" || fail 'Cannot enter the proof directory'
printf '%s  %s\n' \
    55caa55be1da6f50f1fe28803447dadf956497d9633cc7b04f5236d01e7721a9 AxiomsStoragePremiseWitness.txt \
    b180a3eae441574d9a3a7cbcc986ae14fa9ca874bc1311daf261e6fbb9c7373f composition/StoragePremiseWitness.json \
    1898130eb9b1b5b3c02cd61982254a54c24b640ca391966c43c331980f9ecbc9 StoragePremiseWitness.lean \
    05b0f3165085100f8ff935c0b3ef6ca3ca428d471b43468710a5f490a66cdcdb AxiomsProductIteratorWitness.txt \
    f004c8c56a9215c862139badf85262103d5f62149e29b4fdbb2a4cbf93cff9de composition/ProductIteratorWitness.json \
    42b198067cfea218004073b4dbca9b092588a0cf3fed59b39785410197ce59aa ProductIteratorWitness.lean \
    b0cb6308839c5044cc88efd071be9028fa0eff51f87f82ff5dfb63a79e25b186 AxiomsPreparedInputPremiseWitness.txt \
    99bc791a86ca211669732fd9a32158fb60ea9444cd717cc101a87aee4a4f7037 composition/PreparedInputPremiseWitness.json \
    b436a78cf2d958a4b29d60437086f5e1310038cf54e2a632ff68308194d5fe55 PreparedInputPremiseWitness.lean \
    12b49261ec387fb73223187f8eb04b2325a8a89c408f408ff6db604e3059b37e AxiomsIterationPremiseWitness.txt \
    d3b8534522a0d1bb6e7c9a98361dccbee774f6be15541e2f7b3c75b6ddb81d51 composition/IterationPremiseWitness.json \
    7d1d11ffcf00dd99aa25edc341889a039f79d12e162b1846eb396305c71c87bc IterationPremiseWitness.lean \
    c5ac81dc470107b6170df8ea29f5110518a15300ba20627e5f437bbb20c281d7 AxiomsOrderPremiseWitness.txt \
    7ef2f2f908b1c6191ab166189677aeffea915854b1f0f17ce15596c6a88f819b composition/OrderPremiseWitness.json \
    5aeec351170646ecc853937e596224a945fa69740fa7d08706987f2b7e0de520 OrderPremiseWitness.lean \
    d5cbf4724af764e04214c14f12214aa6be8b190cd72a0bcf32b95867d3a8b320 AxiomsMeanKernelModel.txt \
    a25c09ce5e3542e6fc96b6aaa3735868105ad7f597fccb691e170dd73e906993 composition/MeanKernelModel.json \
    d26ad68618e86dab89254309ec33616ccb29a0f618f6ea94a0d6b4a4844a69ae AxiomsMeanScratchPremiseWitness.txt \
    268ad319c28e8dd1dfdfb7a8dd843fa8c3a288011ac7df3ceff2773fdb7fc4fd composition/MeanScratchPremiseWitness.json \
    8dfe1ab2c02eae73d07463bceaf6f59896cd32362094c1caad351b086f52dd2e MeanScratchPremiseWitness.lean \
    25d373bb3ae8a1be0d7b5bda33b270a9f91341d0c82752ae4016b0406ab6e8de AxiomsProgramPremiseWitness.txt \
    c7445e8ddd2ead55201344e610b0d219ebe09c66f73b596a769ed0172ffeec49 composition/ProgramPremiseWitness.json \
    6a6a086f2bc39690544203f05f4ad5cb30fa681affebe4e7cdb0cfb93a7245ab ProgramPremiseWitness.lean \
    9ef133a2d860ec2cbd480093754209c439249c12bc4b538194ddbc27a9693bb7 AxiomsCProgramPremiseWitness.txt \
    5552107d304048f1be11757c77b9116f82ce0ed88acc30116f1e66b7e6d1a5bc composition/CProgramPremiseWitness.json \
    2dc36113a9c6824b7f134237ac539091888ac2bcb9d054a864d6a98a68565249 CProgramPremiseWitness.lean \
    9bc31473df01f7ea4caebb5a91a8312defd9356969ca0495f9c1f29be4c039f8 AxiomsOrderingProgramPremiseWitness.txt \
    6cd2b824df5fc574a3e479736726261fc6695956fa894b1b7c4aa939986f9f82 composition/OrderingProgramPremiseWitness.json \
    58d7712aa1f8646783aad7fd0cb8dde87c1011568b5b7908a5928c51cba5e403 OrderingProgramPremiseWitness.lean \
    99e784344c36e92789609f7972c7d71c19360ae782033c2a4c72102f3ef91aaa AxiomsDecimalProgramPremiseWitness.txt \
    caf97bcd9734c8ea562d35ec8af0706af15306520ec6cd8bda059ad826191899 composition/DecimalProgramPremiseWitness.json \
    f7951b2a0a24b192ba5bd652f9c7ffbf211756dc5abc9725d14d923a40643e16 DecimalProgramPremiseWitness.lean \
    bdb8818324afcd4ba6fd13a8c6c2995a3034fcf721a29242e350e11502910f96 AxiomsIntervalPremiseWitness.txt \
    68bbefdfcf07089fc7ccc025f714138f5efda47f789269f4e44ad9452ada57ef composition/IntervalPremiseWitness.json \
    c84f1e529980c047dbb577a2ebf24847cfb6ad24363fe919c70b6b0a939f3c45 IntervalPremiseWitness.lean \
    80e66226e3a253766f3efdba78dd3bf9ef6f7f6957308abe99bcb9a611e279af AxiomsIndexProgramPremiseWitness.txt \
    57c7bed6bef9374fbd335fd88f8df16d8f291cad5cad668f202ec8949d2bbfa0 composition/IndexProgramPremiseWitness.json \
    1511f493c65252712c4149bbd7b10e37d7a1fd4e5b8a641bc58e8b103c27ddc7 IndexProgramPremiseWitness.lean \
    062a8287bca351187d6cdc73e382a106acc944348dcc0903e809c50345cb3cef AxiomsPowerProgramPremiseWitness.txt \
    1a76f81ba17287f2e12b3e708cae3a7b82b03961e30e212a86825b8f75d5634d composition/PowerProgramPremiseWitness.json \
    b6149919828ef7696f5eea3378fe56609019f4aa9b17daa3be367f6c29a00238 PowerProgramPremiseWitness.lean \
    b1bd38934c6092c042f7b0ff82c6556668da404cea48a56ae9a779e29ec37617 AxiomsScalarCallPremiseWitness.txt \
    105904c28039722c49cc973fac9ed3c3a07d07d32d6b0d8fd0e58319e02e2f40 composition/ScalarCallPremiseWitness.json \
    714f8b139e3e3d332596bbbc0fc47399c4b84dcb48687105f9fabceb530acf25 ScalarCallPremiseWitness.lean \
    320e5742f83913444c7cc7196ac31212008499b476c2a6f1062731d06ee91aee AxiomsIteratorPremiseWitness.txt \
    aee9d9d8be36b0dd8ea0a562e91d6669e2af1674c77251549c4f6f9a9e1c4430 composition/IteratorPremiseWitness.json \
    f505f738ceecd4e650fe9075c82402916ad39e0baff6024874ac29c3e71cdb14 IteratorPremiseWitness.lean \
    1525234ae245ba5cdff685e69c33c8b3ea89ee8df3c4373359e92a3ed044011f extracted/CollectionIndexCalls.lean \
    d97a2c70589a3f54c66027d216fa6481b018d18710eea66d23bf4c7d48fb58e5 LinearLibrary.lean \
    14802deea463a47db5e7267751fe1706cbfe443cac3aaa7e0532eca3c0b76287 IndexOperand.lean \
    d385a6c037425dc3157f6125f56fcf02f56b0b47dcce79218f21e8905156f266 IndexLinearExports.lean \
    a63c925b83ae5f75cd726940b3ac1383edc302378b4bac5e87140e94e70fec3f IntervalMeasurement.lean \
    aea793c30f0e212a9fde8e2fb07dc12d772a5208d12d741b7784e00ab6c0f434 link-collection-index.py \
    182e8646b3d5dcb2d1c7f0de79cb0f042264165bd20c2490e0a65c99f07d5a5d AxiomsIndexSelection.txt \
    4d78b92f9737d14f46aa6fcc514ead78922f381ec630ccdd45403b6a9433d3a0 AxiomsIndexLinear.txt \
    b1c1cb4091663cad18dc65837805a88a7469f884d71439837648be99fb1e1b74 AxiomsIntegerProjectionEndpointAgreement.txt \
    a1648b56b293853f8fcf0a16a991b0ec1bb4674d0545ccb14ccffcddae10d63d IntegerProjectionEndpointAgreement.lean \
    70d36b6011777ce4b88e7b45e3297e54b6e2fc3e99fd9013883bb8cc623ecdb6 AxiomsBinaryNumbers.txt \
    08521000b4e355e08fcaeeb0354230c7f717667fafc73ed205b6e81c6d8fcb44 AxiomsBinaryText.txt \
    a5dbc08e4715a361bd4747d0e72fa3077a097132000843a8369525427e65a509 AxiomsOutcomeDelivery.txt \
    a8265286568d80b62205ae710704871340fc7aba3173d9a60e1ccedb3398b114 OutcomeProjection.lean \
    534a8110e3818f2a6150f184cb492a98c5aa01290db2733678b3107acb8424e5 AxiomsPowerCompletion.txt \
    ae63a9536e8997507718707c4b1d73bfded026a556e88696c20452a65e10d242 AxiomsPowerLoop.txt \
    5f3a68c347316763ecdc4282906da8298245cbce1d25e778ec5e508dde592870 AxiomsPreparedInput.txt \
    2dcf52c16b6b65b8298a6542ab9dcaedb358c365dcb73133d771a5288190fe72 BinaryArithmetic.lean \
    2e77cf9f983514230ebf0c881cc34ff3fe6109310878a54f253150db64daf19c extracted/BinaryCalls.lean \
    f8ca429d98d3869f0014a324ca6d9c2edc2fafd448c29066564a0e417c4ba353 BinaryDivision.lean \
    72608deb9389e04625d991c69da0cec3ddc412ed13440dbd97f496b7c0e0087d link-scalar.py \
    8c17d98d07e2e3b6e28d6307f18bd6832134aff15148b2225b16a995491373d1 extracted/ScalarCalls.lean \
    51bf90cbbdeb0b6b44fe77f30b9e8b260876f83bfaef919ff34671163bc8c540 ScalarDivision.lean \
    b3dfaf628ac1e75ce3184266a8181fe5b6cf178e07b9c833f0c359370fa163be extracted/ContentCalls.lean \
    5c1a1001d1f72078447130716605b316a05977a46bd37b538000619bbfa82ea8 AxiomsProgramSum.txt \
    6187aac07ec6872cdc9b957d3302710685f3d30dd74a82749d86b2f90a2da8b6 SumCost.lean \
    0bbd962ce8e74190425fde7cace7f3802db722a54cd7db60656f283318780fa2 ProgramSum.lean \
    cbb0399aa855aa220ed9cb7dc0829999c33df9fa29a72beb80a612b9f10d0212 extracted/AggregateBoundaryCalls.lean \
    c8f4aae60259772b694ef379ad6f2e2e9266326c00717ad86a114c538aa8d772 link_aggregate.py \
    26da401d73e329ee54a12dc9d7503a572670773d7b06a49756793de3691c80e2 AxiomsSumDispatch.txt \
    211a501d5c4d5ed3a08cfb9fc91e33a095d08b739a1e52da34cad0cb70c99634 SumArguments.lean \
    7f88b7a1c5ac304779410ded9a51592e8f782400f821dc062f897804256af8b3 AggregateContracts.lean \
    60e5491fe6083b8b2266121bebb42bd9c96fc2e701afc87c159e81fbc9114a27 SumBoundary.lean \
    6f1b8eb827706bfbdbfd394eea2f0e22cb2cd9d5644a8d53fcbfd466f7719ce3 SumFinish.lean \
    0cbf08a66b786aa5fd3f1173c73f96dff7ae49ab37996049a031b56355ceed46 SumLink.lean \
    3b519c07cac909dbe150dc570713e849319b471f855d160e0ff2f4082c09df46 SumReader.lean \
    175813346b4b078743dff5cc672ca17860b1ce280b91b4b54cce94297c49deff SumResult.lean \
    599f910b04e6daed0f68a344ecb03fd2bee48180d9c65e43dc6ee6f7fda4d9fc SingleAggregate.lean \
    79d94aacd09db82127faeda3c1fe141ac9c45059bf41749bc13e0a6c65d41031 AxiomsSingleAggregate.txt \
    6a9b6e312fc2cc1d798cf55d8f51e2276a420aec03d2aa8faa1436c6edb253ee AxiomsSumResult.txt \
    8b6c7f2fb8fa4cf8284be338f243bb5930f6e33378c104a4c5c29abfd11ef1a3 AxiomsMeanDispatch.txt \
    9e205566240f6c7fde7963e7d3d74525a139179a92b0f8c71d782289a5e790ce AxiomsMeanDelivery.txt \
    e6f78036249eeb7f6b057add2376b9d95d96001017db2dba3862aeb81e209365 MeanDelivery.lean \
    1d4fc44cd0ddb279f3bf8757a41d5d991678c3397aec1d71cb58975895b43aca MeanOutcome.lean \
    83f105f11471f10447c62ab3acfb093c15985dedea60c51146caaa128c9087f8 extracted/MedianSortCalls.lean \
    7c63bf6db13b23941479afa9eb588887b0da71430ba0b1760c8d54e6e528023e prepare-median-sort.py \
    475192f9b055ec80718868c264146b38a1b5f0fac3b23015a78d05df93edf677 AxiomsModeBoundary.txt \
    5d5737981bc754643d4e84d010dfbf57015bc6b38b26511c350363de26dffb23 ModeBoundary.lean \
    7c29fa1180cb5a7d26b3e0aaf7bb3adee82ffb73e491509f0cdb66da17bdf08a ModeLayout.lean \
    ef84784e316dd7b19d6e7f601c42cadf9f8342c01529f163783f2af688267b4a ModeReader.lean \
    3beb40e0419738dfd27a4f27d7426a20da3625e790905062c7f1e93d7e7fc072 ModeRuns.lean \
    807042721b7be28d9c758155abb4d240dc6db1f6ec4be4dd1bfd74bca9b65e71 PrefixCount.lean \
    0a1896aa72bb781530d6cdd609f4a5b9eb482d7eaed640ee2198c2e1bb76b943 prepare-mode-llbc.py \
    69e85b0ed12409195f2e39453ad866117c32e66e303cc9aeff9de417a2429a6d AxiomsOrderEvaluation.txt \
    e309cf671bf1b17936a6b3ea710845699b9ee6c94f1aaad5ef9c41bc26ff208b OrderEvaluation.lean \
    acf5d20ab4bd3563b482db9e6e042b7b651fe45b8e5f1daed5e1f0eb52851ac1 RankEvaluation.lean \
    595dcf9fb0305fdd1cf98151ce002399d3d3fca81ef891aa37c84c3ebce716da RankPair.lean \
    07e8fa3a13410bda0bc4d78f3fef6409d5ecbc43c67b3ea0a4c866d0a1a267e7 RankPublication.lean \
    d95226c252342a6f4c49ec15fe0f514fdc6df19f7a258f606da7b13da7f114ee MedianReader.lean \
    200f018e47f809c40bb42e6c3a720997ee9e3afd701334712a60f678b1b8ccd6 MedianSelection.lean \
    1dbe61edb67ffd6d00ae76a2a034d644c86a34d7872fb3e5c18616553ee122c9 SingleMean.lean \
    7dd7e65b8ab60559eb12bc3e0dac87c4108e96a37a02a303012d86bb115cc034 AxiomsSingleMean.txt \
    c9fca4b9614bee5a48c4c03181202d8c5f79d6ef4d453efe432acbaf5e7a6cac AxiomsMeanResult.txt \
    cda94c74f774f32ef03a9208c9439629890314e7cb2be2744e526c0147b7b294 MeanPair.lean \
    4ee9e1ca6440d1426d8eb0e0da77e2189275195fbf88549db5aa4dd063001847 MeanResult.lean \
    d6e8b5b183a415048ca04c6f0e19a62b1d80ae303a2e0e2ff0dd48a92fd3ca2b AxiomsProductDispatch.txt \
    0c019d7ac5d1082b0a98f65761ee3033f688dc56906ddde3c69ba523c7a52454 AxiomsProductBoundary.txt \
    89e7d30d9f841dbf16ed672819f44ed45f35bdb4d1a100979a22911d6806aecd AxiomsProductReader.txt \
    df66ca35650f5089993e59e2705e2fa2c973defe3a64dfa0742419c5c9391e6e ProductArithmetic.lean \
    57215cbb65addfae110c77b640e2af3832662cc9f586cdc4259a6f04e2bf1c6a ProductLoops.lean \
    aede0fbac78109c237dabb2c544f127e373aa2a45cd56aac2666182b26357c4e SingleProduct.lean \
    e1529bf389307a6b10f088d9506c8ab924ffd93a9b96aa1e99787c10081df5ae AxiomsSingleProduct.txt \
    91c66043d3dfb5b682fc05ed537ec1b46ce51a5e592c8a22d6bdc5034ddca58e AxiomsProductResult.txt \
    2eaa556d47f4186c00d68a367582ac490b1d4037ce32eb0f202dffe8b4048712 ProductResult.lean \
    a43dfdbfc714df640776b822fa456e738ad1c3372e2779944abebd045aa604c9 ProductBoundary.lean \
    47585f603199e82a658d0f3aef74da6f3ba5f6be34dd424c64bb40de71e0ccb7 ProductReader.lean \
    0b6af6d47f93a95970543d5aae367035311aa995aef8d21a4675116a96403ac0 AxiomsStddevDispatch.txt \
    43b9eb5bf4c0bd3a613712a75a9267bded5821c2a6570934df1ebad463749946 AxiomsStddevBoundary.txt \
    c6ab82748b874278f3c9b78ef63969a198f0bcef47e5ec98cd01940532454394 SingleStddev.lean \
    5a72c8f0799c25e4a10b60ec42c35a7e96916750b22a72998ed673f745eaeb97 AxiomsSingleStddev.txt \
    34ad368ae4de934f8a11070352eab8b0751c888842ab4284cd7ca5425bfbb300 AxiomsStddevEvaluation.txt \
    e4d0ec79fd39047b2b938ce9f3f1b7651c8bf4bad9d8847e28121c1ffdcd459e StddevEvaluation.lean \
    daeff591d3bdaa69558e0351766c7ec3a1dd536817887c1c52be85cf3b0605ce StddevBoundary.lean \
    be95f290502829ea61630daf8e96e6faef44be1b106d26a0092820406f89e841 VariancePlan.lean \
    3f75d44230dec8e26defeab8253af25f6195410a12b220d68bffefc425d99776 AxiomsRankDispatch.txt \
    744982de249649fc7543b0731a3a08261808d7fd0e7dac6897c68d358044f604 ExtremaArguments.lean \
    6b663389abff19de29fc8019c4dedcf31b696a45f42da1f530ceb2a8f8ee5d9f AxiomsExtremaBoundary.txt \
    60c4f11aa212e960b4c18fef704e9c7158e5425da1a909ba5b1473931d3a6a19 ExtremaBoundary.lean \
    8062ea4294c5d38c80d9d51db6d19edb8f352df21dd74dc842d369846070cf02 ExtremumChoice.lean \
    1d596c38ff6ca6cbec27d85be205a6071d57e69b3ac5a05530d7d3a8d8f85a7b prepare-extremum-llbc.py \
    cee24de5dbd79a15dc3cb76f929054af62ac8a5ae714108cd702922b9e546138 RankDispatch.lean \
    c2391e3cd31871bb5ab4a3b24eb6d85073337ddeb4c572fa1b35b9727415ee4b StddevDispatch.lean \
    ad04786e999fd8b4ff66868caa01d5a73c17f4ef5c228b36cb6579a3c8dc3ae1 ProductDispatch.lean \
    73dcd7327c438029c0c8434c6ea84f99b7078844d15da7732abc1614278d4dea MeanDispatch.lean \
    1b22fd9e262f313e699ea6d6edc0a8c2a4a05981fbd958e54118cab829a64014 SumDispatch.lean \
    48b93ffa188172eb801750b3197fc09c91be8e9ad35bc5e34f7cc57f25b6ef5d AxiomsProgramEquality.txt \
    de46329ac14f4cdd3041f81c64d5b815f68431ca3b6c3777e7c101cf2cebf3cb ProgramEquality.lean \
    5349a03d95655e060a009807054dc9046c96469b92c509770572bb86738f5cc1 AxiomsEqualityBoundary.txt \
    231aae5eb4385e2d4b859f04df38c94fe6f9968d56a2fe03587fd86ee77e9955 EqualityBoundary.lean \
    86c77b59f8a63925c24477101498e27d7d58919e61d9fa09e1e2379a4dfefd25 extracted/EqualityCalls.lean \
    1e790bb3fa250d4826e9ee31e15be7d324f4f574007139185c791e2c8308f5bd link-equality.py \
    bbe144fd2b65b1f548bdd01f03a689b2c4cc3ba68b7dd70bf6418fbb3e82a43f prepare-equality-llbc.py \
    7cc122725d14d032be6e2e51d2e8ae18d383a3870a651d41244d82023e27c04d prepare-equality.py \
    612bbb2aec4a8085c8123f683565c5a26b9c4827d9e23ada8d3f374a9f3edbb1 AxiomsEqualityDispatch.txt \
    ea464837e7c1df80e338e0d8bd525945ed865d4129321fb46a7eaf9870731d6b EqualityDispatch.lean \
    d5d5e6946eb441c479457d5374b8a9b07d5e78b6afef46c624b13b3c39ba8012 CountBinding.lean \
    f4b4b9d898bca3b834504876b7d9d9ea0e5303e77f85b48dd2bef7eb72dfec12 CountDispatch.lean \
    5960a34e869d44c50471abcb522f1b22f2156eca69281983491a4bd42648bdf3 prepare-count-list.py \
    168ab807f7b3fc359732c8c9fbe169907db1bb0b6c1a45b667d7c280c2990743 extracted/CountFrameCalls.lean \
    c73af59949c706e32f2b7c0cf55df9ce401ca2c30adeaa381afbcff4fbfa33d9 AxiomsProgramCount.txt \
    8a2ef58fa1c43b7a5866e5c949634b492823c8d23ec839cf96dd7ca2c2325ec5 AxiomsProgramString.txt \
    4151ad9b703d9a18d845269ded9625d1efe2a308cc0758cbc981b1e5e74240ee AxiomsProgramStringNamed.txt \
    f0b848766f46e993b865ac94bdceac5937f8826657d05355ba8aeea7d5675270 AxiomsProgramSingle.txt \
    624ff9f9a989c91bf96fde082614116a36ae5d2ec238e1813a42649c6e48987a AxiomsScalarSingle.txt \
    345fe03470e4fb7843e29a5e8d8fa443f82c7460b4895507c1072a907dfd0cd9 AxiomsRootDispatch.txt \
    13b947eb3e5b779233bd9d8122a17cac518137144c510e88739c56021958d4ee RootDispatch.lean \
    85513e6ae3512cabbc359e7d98ba2895ffab6757dcec7bac932b359a1178e801 prepare-transcendental.py \
    1c91aecfa1248fe7fcc36abcf7d85951a8a5e282b8b2ca95a7b877ae14bec9be AxiomsRootEvaluation.txt \
    4ad85455d5b64fda870845236913e7a1014ff27e9c00addb097179ccc06dd8c6 AxiomsExpLogDispatch.txt \
    88626a1c333d72fd29e104e65a4d1b9a3f0fcfacb58e2d973ed7fdd8c0f52386 AxiomsExpLogBoundary.txt \
    7c99868e2f53d8185e7096e3c86bce7a936336c33b5cb9b8d4c608270d4c876a AxiomsExpLogEvaluation.txt \
    dc4c0bcfb77c9b41d5c2af14496ba1c016b2effbc39fa0f3866c1ccbf6775174 ExpLogBoundary.lean \
    deb05213b98a68570ea45827c20b85247735a876850720c1d7adb5fa9db9b47e ExpLogDispatch.lean \
    aba1513bb4f3a26e868491d45f8e4eedf0225baaca1fd1a73b157b6b36c1bd27 ScalarSingle.lean \
    1309c512c9987bfe18f603842c7377cf199f5f368ecc6c4c742686eacc811039 SingleComputation.lean \
    3c09fcd1d019341cebfa9b7c558e8ccd4a13a6ab85ba7c6e4d61802c0e147373 AxiomsProgramRound.txt \
    7b777a415ece77e0caed7c62acd901845633d41f77d3bbe8ceab970e51293d1d AxiomsScalarRound.txt \
    b8aa7bd057d82aa464a3a4d53fee8c532f914484fd0a0e52ed63130d8d6383cf RoundComputation.lean \
    178b789abb29f1be6be9da0221a3a0c2fb08d77774c68013441267d4b8a456b1 AxiomsRoundInput.txt \
    a344db14d37201e40f0e088499b2777c35d347cef74ac14208f3d9d772b3cfbd AxiomsIntervalRows.txt \
    486e0921328f82c000a49001185946c9d568f78a19c09df9290cbf3f4a5f4cf9 AxiomsIntervalProgram.txt \
    bab133d3028ce7750eec20c66f624d0d7761087b07e28bcf4caa328f3ca57113 ValueMask.lean \
    73d4698ccd0f46ee5b953d04d4af3a778c92a4dd4ec4f1dee9978c6ba9f2aca5 IntegerProjection.lean \
    54a9eb397cfd900add1efbc82a6d9b7405de4406e39f5c93b4e206aedcfee224 AxiomsSlotBinding.txt \
    f876a661f0674a4aa7dc81a619659dd36e534717ec3a9fc52b12387b00b81726 SlotBinding.lean \
    ac77a764e47e5d8ef661e7814ed8fcf8476613b86b1197d1808bd3951506acb9 RoundInput.lean \
    a5b20944a90494119cee01ce7b1271cca7fa0a5223b9bd5e5a81bee2c6acb6d6 ScalarRound.lean \
    208975054c909c92f316e450362979c7e6e00f62a8eac709e37d762934f5b9d9 AxiomsScalarModulo.txt \
    2babe948c65b42906d3ad22e9f61e9f421bf4f623cf4051dbfe552f7142c9369 NumericBinding.lean \
    65d58f86ea54e8bd533dcac602d9137c517ec103f6b6a836feaedd0041b0ccc0 extracted/NumericBindingCalls.lean \
    94b20e69261b34527def1e416feb39ebdfa5e104ce4da2f5c6058b35e9c0e958 ScalarModulo.lean \
    fea1ad90d7aeae6b4d39140b98468b970b579880e79bc0362167a48620a61927 AxiomsScalarDivision.txt \
    942b01c52567f95bb92f0dc4f0119f61115376ab168db659301ba3e6bc173453 BinaryNumbers.lean \
    09ebb677a13f2175a3c3a49911d060655b6180d335a0dd699df1a62f90712629 BinaryText.lean \
    91f359c3d6acbad46227a536e1f2efee932619d456e10b30f8bdf34c73f0f2b7 InputCapacity.lean \
    d374010ef1a6941b72796a0ee6637a4ce60cd63d4c72cbd9ad0cc4c05d9762cf InputLookup.lean \
    efb4d33b66f05e6b806de1413ba61f515d21eb22815df176ce2c11309d92dbb4 InputRow.lean \
    aa6d5f19118c3ba01c1ed91c3f5babebf51f5e5672836f5dbb0c9e65734822c8 extracted/OutcomeCalls.lean \
    2a64fce632ecdc7e60404619c100b07e8b7bbba2685c3524775e38a5dd5e51a3 OutcomeDelivery.lean \
    bc985c690569a2d75d1b2b705bae59d17562b16c4df65913b7ebbd51a934672c extracted/OutcomeExecution.lean \
    dec15b3c793e0278f507efb4d0c1ad520b995252d4cb898ca225ddd9f73c1ea7 PowerBinary.lean \
    02699b1a3dd67f6f1b282be1da9b8511e5f41fb8c2d767d1ceea73ebe3117b0a PowerCharge.lean \
    576bab365e032e274642681bb513840ec1a2d6322555d02b0ead20e1d56a5ed2 PowerCompletion.lean \
    bb7ebb85bd3a26757381612468f9cc5281c6246bcd65d41eb5e0776bff4ced19 PowerDiagnostics.lean \
    4fccaeff23f84ff5b2b627a526551fa4f456e958848bdbf659d94886e322cf17 PowerLoop.lean \
    92cb4fd695f8ce9c3e200f8c77cb7e408729503d02c55431a1d6edc9a075db24 PowerPass.lean \
    99d2786f60a585fa7e4129999eecbbac04a42251066096496b7e89fa0cad223b InputValue.lean \
    70a2332b69047caed1f3095adca4adb051c41fde0bfa93e65cbc6cb9663ac670 DiagnosticText.lean \
    ba109a425be37ff4e2b76be0936d36de0e077800f0ebbbefc8c7292645b39570 IterationRejection.lean \
    3d7f254932c01b974a04730a9419a3b863af195133a7957e599f571be403d6ec AxiomsIterationRejection.txt \
    14b03a99ab3078fce677109cb61edc36f1a610607b4d61ebc5b42fb5778556da extracted/IterationProbe.lean \
    c0586abcb2d0845c54ea7cde42ac4a7e6de581418dbef003d63be2802f7f9d03 IterationNumber.lean \
    4ac331c43ef61ec6e506a8a072bc240c19ea3eacf5118f1a9588a3f3b6d7f72e IterationCursor.lean \
    39f15e13b38ed99ebd3605e7433c8f7f57d6bf04b4c5f19725356e7ba2c502c4 AxiomsIterationCursor.txt \
    f938001e6087c8f011a9811eff6e72481e8dab1dcb010927ea93f1de1cce2b4d link-value-model.py \
    aca4527a6c201ed31ea1d17f88a3d7f026abbefe9b66d0020034090617fc3a52 extracted/PrepareInputProbe.lean \
    c560e75ac38444e8fa7ec69b1fdc9eb4d99f19f62179b90e335f9b483dce839b PreparedInputCalls.lean \
    f9ad2b17c6af7a22a47261fcb98e0e70f33e2b162fcba3cfa4c67c5e8721b07c extracted/SlotHasherProbe.lean \
    96e5857c958b821037aa40c153cfbeaffe0be84634d5561b6dbe74944bade3e6 SlotHasherReturns.lean \
    10b1e4a84bc064aa5690a4cfd0bc1333b8ec34ba71cc3a91f5b974efa599a7d9 AxiomsSlotHasherReturns.txt \
    df2b9869628ba66541dcb00cd2d51d1f95e238aa00165b1d54f701b2f17bd7bc link-binary.py \
    fb406b7d2cdc3378cdc02275160ef12a8987de877dfec02683b6fcd733e26e3a link-outcome.py \
    573667c4e7bdf0d675710216217bf0f452dd67a976a1729092f1da6fb0ad6383 link-outcome-execution.py \
    3d1af2463d60d9e7693275065b6297399152d4e541c65c1bd3a6eb3de1bf4d96 AggregateOutcomes.lean \
    26b3990fffee69a2c17923d5fa802b91cb3a36e98cf3816663ba36106e15890c AggregatePublication.lean \
    015b479382b263f2b6f34707d450ba5960b9fa5faa6fbb3e67e2a83173de7751 AxiomsAggregateOutcomes.txt \
    78b28d50c7c244f3a726eaf8a07d5c55ace6627b6510ee4cbdefd7be3ddef4dc AxiomsContextEquality.txt \
    9b04fe27bb9eb87217add4fe24b94eb8ad72fa1e5306c21598de3194e9174c23 AxiomsDecimalStoredNumber.txt \
    229c6af88d32baf97a8b22dc7f0b55307a78a0b7f75928de48facbe8b886c997 AxiomsDistinctRepresentatives.txt \
    448936612627bcbc332964e04542f84d863e0a2d61892b05ae278be8a7c2000c AxiomsDistinctScalars.txt \
    b9d674097097a2aa546f62ff5905ef9b7762f7b536526527b753131d0cad21c9 BoundaryResults.lean \
    606750c7041010c9b627c48a08a61b4c51cfb31e15b445f6ec269bd7443281c0 ContextComparison.lean \
    3fc5ddb986f6004978b01bb5908b18ed921e9f7836b5f0775dd9af0a7227a99b ContextEquality.lean \
    407d34070f4e6909b4e3df0e6988b8a6ec90a136614cf53caa59c08cdd2d5328 ContextKeys.lean \
    b368e6a3644b8a28ec22229fc8278d32e9cae15af36f35b4c4f942f9ac3f41da DecimalStoredNumber.lean \
    b4a139cc83834de3bca63a5407b023922e87d75edcebcc3a8a6bbcee6750d98d DistinctOrder.lean \
    a601b20abfa272e40dc4379d7fe03175ba663981e22594740d3cc22034cfdfdf DistinctRepresentatives.lean \
    1debf4994a1394972b20cfecd2eea5e86a405ebc0d1e39900054dabf1b5eab23 DistinctRows.lean \
    aa58b06baec4015d339c26b6ed92946335255cb1f7dc761174fe74968d2c7f2b DistinctScalars.lean \
    b7e93963f6580c365b79dc134d29e3984b0d04def3ba7896272a89e385932ddd DistinctTraversal.lean \
    891720479a56053e6503792e25843532f279ab658832889198cd3c2394b8b77b AxiomsAggregateTerms.txt \
    506bb3b5995b8fe1b9953cc212de616d9a1c095778a6521e8982fe1b12b05b5e AxiomsDecimalAggregate.txt \
    f2c4f3baca2062ca7867cb60c71adc69f1e858cefca23b09f334d2f3eda82a07 AxiomsDecimalArithmetic.txt \
    f685969c95b041997d55513cd775f311bebe1c25356f2a15462faec517300d47 AxiomsDecimalDivision.txt \
    b79b66508bbd589dfb934b4d517b042c37a7d5c7e45f31170ce8b097c906a225 AxiomsDecimalMean.txt \
    1188e17f1db9c0ffc3f7f14c189f52f8bad5e88bbedcbeae2503d01949dd46fb AxiomsDecimalQuantize.txt \
    ec790520f796aaaf823e5ad59ac4f1c123b8f6a1d9fc159d8b61e947d92ff982 AxiomsDecimalRootCaller.txt \
    afdd8fd6eaa9b72a395e995677b9ed98145421e7103fb95640723050e34afe26 AxiomsMedianOrder.txt \
    70148fda59c86cd319d3f0e3a7d630450f722c6032bee8d17aa01567229dcbc8 AxiomsMedianPair.txt \
    7c7cb71cf77e71b00b8e73e62a9001580396033c6d791d4962d135df74327bee AxiomsPowerOperationWriterBridge.txt \
    9dbbb27dc099d21fb22668af803197d813fa2634cecf24166a031d8ade82c0e5 AxiomsPublicAggregates.txt \
    a22acd496c769f49ad5e011fd0220620d82e51f2f12c879f1ec769b404405f31 AxiomsRepeatedSample.txt \
    edf104bbb90d364b0b6ae6467a3fc31982c02d23601e5aea7fcf5e39b534c4fe AxiomsRootStorage.txt \
    fb72542b111447ff438ba347873b297f1b1291a8eb6c4949b28af8fb9273896c AxiomsRoundedPowerComparison.txt \
    dfe7f4eb18ca69ccc571d89e3b7e233bcd6258c3a5f4256a7d0f9371475cbace AxiomsRoundedPowerComposition.txt \
    6bbdbd3a20f9095f46857c4c3876f454761a8ce6e8d888fd651ef3027bffaf13 prepare-separate-division.py \
    a74f1b9ef96d8fb3eebb4c709f424afe43b096e900c5a10657eac6e328fd6292 link-separate-division.py \
    db2498802e2ed7c3aec774073c5fed14812f3d5e5e3ec509feff861a00ea741b DivisionZip.lean \
    faf6c01f68ea338b4302dc50928c19b1351342ab3a3a40cf275725457bed94c8 extracted/SeparateDivisionProbe.lean \
    667a87d8d5417d945cc31ac7d3737e5c1845d9b7d7d88d98b951367dd8506d38 SeparateTraversal.lean \
    e8f5140cf248802af75126e0167f22ae1de3a0e464447d3a63df4a905bfb8e55 FixedLimbDivision.lean \
    1071dcbf29ed7950a964ef02d2e522234ff32709a0dff8d21920bf8ca4815350 DivisionResults.lean \
    0fb676462093121b7c61e55047ba7e1bd3c83fec0114c9a0763d068a73fa4c17 ArithmeticDivision.lean \
    45d864c1f49802dbccffa856e1b9445f1a8b688528058090c2b07b5f10ae4933 CoreDivision.lean \
    2e29355e4624e89dcd9227b4c8d56e3f68c1cdf459e08d5fea8539998d9b3685 CoreWriter.lean \
    d2d9187ac0034302a5c4646048866e1675c7d5661c6369ceaf76b590c0eddabb PowerWriterWordSearch.lean \
    799726751badab56e2b49580e92ca7ff177a460991ef22d159181d3ad47b4b06 AxiomsSeparateTraversal.txt \
    863a29bc00c78a13a9511edb3ee090549e67522af80f65f246849c8aea7f5a32 DivisionZipAgreement.lean \
    543dfeff170775b0d8453895353a3b3a6e103a1ac55d4ce15651ff533a1023b2 AxiomsDivisionZipAgreement.txt \
    3aa76457ba7b1f9ec3760e7ff8cbd3d17d190e20ba9cb748d7d51090e821589a AxiomsDivisionResults.txt \
    2d15a74e70488693ffc6825b8786efb68efe619fc0f6c45124c8fc3f0ced1939 NormalizeWordDivision.lean \
    ce2ee404cdb8f4510c2b1098d061a47eb1fe6a5dbd378d989227afbda45635b6 DivisionWords.lean \
    3f32e95f6489866ca366d6d9504d895cf1a3a84df3305243dd3808026d5ae49d AxiomsDivisionWords.txt \
    a8cfb516fe627c387eb70d432ddb1e7c0c978cb8f74d2a92087ad9f5a606bcae AxiomsArithmeticDivision.txt \
    a4552ea7019bdcc2b1728d2837b11d92601a4997bbfff28d496bd017210686bc AxiomsCoreDivision.txt \
    01525efe86792f10ee76a87f49254f9c63ecb63e57fddb0f9330747f52626852 AggregateArithmetic.lean \
    b3c6c6de692d3c0a6dca89aa42f3622c2371e67815e1871b4654517197756f03 RootArithmetic.lean \
    29d938e0f634677a66db47a912791e99ffb85a43bd10ce6fdb9971ba5e2fd904 AxiomsRootArithmetic.txt \
    759872857f832045258f68eb10087ee71da3448774110e965e27e54ad0e257fa RootKernelCalls.lean \
    6f91818c3ff44982b6e48844b5ce0d2634155da82bff7238743d9ea6d42dd988 AxiomsRootKernelCalls.txt \
    5abab76336c3326d3443edc3d47321d10d660808fce7604d585ad54b996d3f69 ExpLogKernelCalls.lean \
    b6845de20953238cdf1b153b628b0dbffb672bf780fedfe5e8aab9cba4fb0e6c AxiomsExpLogKernelCalls.txt \
    de472578e60174a4bee8883a10092c0a353a9dd3d347183bd34bcba29e1cfd13 AggregateDivision.lean \
    5da94e48ba9fe42584e424d1b57283ed9f20a2a2dd5543a9f316dd35f849d7db AxiomsAggregateDivision.txt \
    876414e0a5a3269953354e83632c360fe90fa8d04b14e7aed4cc2d7218901636 SignPadding.lean \
    e9224d7bfc6e8e04bf36fde2e9c06f708e135839987e0d471fe97538ecbfabea AxiomsSignPadding.txt \
    8885eea55dd97eec8bda628c50be7af2a66e0c5d1299e25407a29eb3b914c8d0 IntegerBoundary.lean \
    3198c7aecb474ecb2eb48a2145d48f5d3c08634ed276ef9a78c94282ac91d9a2 AxiomsIntegerBoundary.txt \
    1a7ab4173a23f05c0fed79dc1569b3b2ed39bfa50776a851270b920dfd3523d2 PowerPreparation.lean \
    d7a6c51e8a1fac813365ad1b228365167211e30f7ee0ca6365881e24d0beafea AxiomsPowerPreparation.txt \
    59fa41810c6ea51056619cbb645b539647788a4d61701019adee78f982d4b751 AxiomsCoreWriter.txt \
    069c989340457e204a2613455c19e71605caf6b32c229e9cb20c404d4825a41e AxiomsPowerWriterWordSearch.txt \
    4a566c8383df1bbfcd709b883c576a082e7303a2bcb5b8a6c84394771d6ac04c AxiomsCoreByteSearch.txt \
    1e69479db2a88010affbf111cbf7a74cb75edd0ca90281eae1e6b7b30a0be76c AxiomsPowerDigitsByteSearch.txt \
    1c7a7d8645df774636cede3fa909c41db53a5ce3ac7f22ad533f1946cafd130a DecimalRender.lean \
    4952f61d83225598b3216ab6b06ab4b9e5bba9d60859389feb9274a665c0e522 AxiomsDecimalRender.txt \
    f5afbeab2b3fff3695e9342aaea371d87aaaf420b65979e805482750763c45fc DecimalConversion.lean \
    85726de6db62cdb8d5725a30cfc20f6479fe090ce53f2d93a1a0717642f03dc0 AxiomsDecimalConversion.txt \
    a03d90f8f5a68f24077096a8ee5b8500aca318ed28f779432df436b08f08b823 AxiomsBoundary.txt \
    49e7e810956a7e5bd27871db1df902513e024ca85d8ea130465a44113b3472a8 AxiomsExpLogScalarKernels.txt \
    637de67b09d2c7491bb369d219091858343094679a7a4b218ca6ec44b62b9c84 AxiomsNumberConstruction.txt \
    e6b90d0f4479699e2372fda119aa9fe92ebb30b32fb980b16a3dfd9cc515ba37 AxiomsNumberConstructionProof.txt \
    0186c62fd2d480647863380671431b7a746d352beb227ca38195fffbbd888eb5 AxiomsNumberDomainProbe.txt \
    b80ad125614712b2f8eeeca6b4f5045ca34e4dc785518ffd85296ea313aaa370 AxiomsExpLogAccuracyProof.txt \
    b6776c4cdcdc1ce719d16c0026d6f43eff78cfd565525c3e09e9c5cf8a77c7cf AxiomsExpLogKernels.txt \
    b1c1233df006e37481f02214c43728f24a0054aec5d9b3fad3f8bf225cb34452 AxiomsExpLogKernelPremiseModel.txt \
    f719169608fd4fa646eccc58660e0a3a10f2ec659a0582f2d1e5746d9cd419a2 AxiomsAggregateDecimalDownshift.txt \
    ec79ec2ff82ad8785f331fef27ddec1335d938cd308fdc3d4505edb3b76f46e8 AxiomsMeanQuotient.txt \
    9b200d2155f49cf647c892f7c2de6a99e85117f0b293c8f3329d4e823831f14c AxiomsSampleVarianceMoment.txt \
    22efc2f61509589cce306e50602cc2049082c55246d0d461fa5aaff5765f62ba AxiomsPublicClassificationProof.txt \
    5112c05523584ab8da7e08b3e79765b0365ceb4662b4ef874daa5618da7aef4a AxiomsDecimalTextRenderingProof.txt \
    8b0ad3a17d1ec6356a2e17f597135e1532d57c89b2d57bac71fef27435aef6fb AxiomsProductDecimalFactors.txt \
    5b94bb31cac617dbc76c1a608c11c380c33300af675865911e93eee2486cc1f6 AxiomsDivisionNormalizeCanonical.txt \
    19446222cc54fda1cb4db99201fd27b8671660c618ff740b8248b685ec234683 AxiomsDivisionProof.txt \
    a04e523ddee82a955ad46b9143b47c24ce52c0fc2561d84b5720df1bbbb7c328 AxiomsDivisionQuantumModel.txt \
    e38c31cdcdd45de689cadf7be4015136988dcb566929f45342d4dc2c91510b3d AxiomsDecimalQuantizationSpecEquivalence.txt \
    222e253e2060b0134c55391f6b9c5de5a22d0eb98e4f5474c7afe036e50b2b2e AxiomsFixedDecimalModuloProof.txt \
    bf41660ff77d44513c7b27ba26c682d43ee0b9571f5fe1bb8f359cd898368417 AxiomsIntegerProjectionBoundedIntegerEndpoint.txt \
    efac5e7afd880a7b0021d1627ba09851cabc2dc593bf63f891428423f1ddd868 AxiomsIntegerProjectionFixedI64.txt \
    1e5d5295cacbb677aa495a83d3b042a5dee1b6eb38ba747fde74576309832bef AxiomsIntegerProjectionIntegerParity.txt \
    f3f615444e6538d3f109752b05d265adac30fb22d3e644e91abd52be4127d22c AxiomsSquareRootStorageDecision.txt \
    3f92daeafc44023ac1236943f166b190d159a6765a36db5cb0d647d051bfe80a AxiomsSquareRootMidpoint.txt \
    aa1baa5f7738ebbe538440c1f4713d4c8e9754cbacb705e183daf0870a64f2e8 AxiomsScaledRadicand.txt \
    4df76750ab3ede68946786b10025643bb4fa8d30f28edfae4265513aa768ce6d AxiomsSquareRootResultStorage.txt \
    e237c0f041f207e4b232339bbeb097568dddbec0f37becd51d01ceb2092b332f check-public-classification-export.py \
    74403016d061029f642409e15b3601adfdcdd3bfc53a5bddd5860174777ded0e check-decimal-text-rendering-export.py \
    c1667769b20af846ebb203aab3f9e84bddbb9cb19d6766d1bd9104eb0ddf0344 check-quantization-export.py \
    41eb7bb83ee31a466188fbb2a5669e3c3ccfd93fffaa1436a635c0eae23ba786 check-modulo-export.py \
    44d75efdaabaf00f05c8e13958b3e6a08389e0b5bd105d564d551c614dd00cdd check-integer-projection-export.py \
    f4f1a94d6f458cfbf24aedd08f96d82f5eea1994d6a172d7611f251e80b3b3d8 prepare-block-writer.py \
    2bb1360f54dbcb6299e6110db05cd22b4a757802cbf743bab8e3481d6b71fefe link-block-writer.py \
    655d10a57a9905ffb0c54786e570c070fc21c7f36ebed982aaf99668938ec381 extracted/BlockWriterProbe.lean \
    c5e0d77f16f2914b6682f659c905337eb401989400c456c1604830b6e07dacc0 BlockWriter.lean \
    879fb331adfe5747601094f4ffc50235afb52e2754d6046d885f775a8647c137 AxiomsBlockWriter.txt \
    d0b181d68799b11290bc34530ac49832b1f49e5fea88c6ee336b5bb9a49c5359 prepare-word-division.py \
    ac555131280219c19c3b25a64d2dbd49123e46d9faa3399447d6293924fb592c link-word-division.py \
    6a2086edca1aeda79393f38da918647d7070e98e9d1abf5af5655f154ec2a121 ReverseWrite.lean \
    1234d9fb651f6520d2fc7f67c9fcf053228bb8f5c474960c08bf00114ee0f70f extracted/WordDivisionInPlace.lean \
    e1d466bce6d0c08cc17867bdc9ce8784ae50a6cdc2ada0849fa27741aabc9f13 WordDivisionTraversal.lean \
    670623a44e70593a59f6143ac25c03a2c9105d505de9d71fec812072d4295508 AxiomsWordDivisionTraversal.txt \
    1b471ff417f21586b0766b3df03c1ec4f07e274a396b638307b2b3c3e420e32e QuantizeWords.lean \
    de4c9c46035afa4c2c89df80e5e426325c340f9a0501f99dff8fb792ec3b5fec AxiomsQuantizeWords.txt \
    1037cdbb875c70c5d188be3df641c3493958ed7221ca291843f10d6915d7168e SliceSearch.lean \
    0f0d0c61be7c3befbc91df3273e3d5d1f541e4169e3f3ccb96837595aba1645c AxiomsSliceSearch.txt \
    3cd63d4b0e7db47c219f5761e24a6cb4f4c228e0fa4907678f4634b1ef9dee4a IteratorItems.lean \
    a7fd0e0807d70cc189aaec0fa48c14a3ae7cb60c7eccb0c80533d88bd9d3ad31 IteratorOrder.lean \
    42b37df21b71f1d254f86b5070745ec530671f51157c4c98c5e3e05bdf87293d AxiomsIteratorOrder.txt \
    60ae26f48f8842ef7fb94ee33e773327a641908e44e93911d78472c29ee80589 QuantizeWordSearch.lean \
    df9be048697e243783577f76baa001804e37a5e528229a2bf6bff233a7589388 AxiomsQuantizeWordSearch.txt \
    0b35b1608942ff1237bf3fc6d441fbac38a68b8703d0f039fbbf4ece160d9aba ArithmeticWordSearch.lean \
    419651421dab57d2f39a8e31ce5c5de9fcd8f3d53219efd56038fef0b84996b8 AxiomsArithmeticWordSearch.txt \
    729cfad9213ccd73988987e8025df4a732b0d68da0ad11955511b5a570429884 ArithmeticWordOrder.lean \
    fb5f538232e3be24bf6a54743dd28ff29aaa3f286e3efaaca31af590c4b4e280 AxiomsArithmeticWordOrder.txt \
    6602fd774559ea165d61ba1ccf446f79070f71fb3b293c5abcfeb6fdb3751d63 DivisionWordSearch.lean \
    25309e05dd12f92e61cfcdb24a4b785676d72d37b316f7a18050f9d931cfd707 AxiomsDivisionWordSearch.txt \
    50ac55cad6744f475ed99b9c6e0aa384e312cf440593dbb450428ab8dff7d50d DivisionWordOrder.lean \
    ad33165403b79b2e0bedd6bc1a62a75f80081c6caf02abcbecf60958fce0f7b3 AxiomsDivisionWordOrder.txt \
    7bd0b21a2f11e4dd8d258b7eede7267bac5257e25a25fc574318ae6950677a12 ModuloWordSearch.lean \
    899e6d2b4508f7ad5a0e0a76ea2fde845c88bfbc8527d95fa36642fa8fd8570f AxiomsModuloWordSearch.txt \
    6f625212a789d65465e8171572f72e73c79db3a55097d10ad5f384d9e0e72e77 ModuloWordOrder.lean \
    ff0b0c3e853565d9113681f87ff0c88e5749a293fc1049ca958949a59e55ee4d AxiomsModuloWordOrder.txt \
    4c61c4d188ff6cabee3056544ae7d3311ba85a0fbe4fd5fbece7869567a5431b NormalizeWordSearch.lean \
    f513bb31bb8f733f530165976240eba1a7b6899056101ead946baa92b3c451aa AxiomsNormalizeWordSearch.txt \
    58f1275162d574fe594a842a706ba190b2253ca6aad87d8e930e3fa3542be8c9 ExactBoundary.lean \
    15519db03ae3e5cc4d68a5edb7a005523d15ebdc648d2984123e80b9dbd8a6fd AxiomsExactBoundary.txt \
    a0f7ecf2c996550d45648f18add9ad48e9c28b047c811e15d8bc1290360949d5 PowerAgreement.lean \
    f09af878b84ec1162f0fc12c862c3485087c0f523f05273ab0479c27271cb39e AxiomsPowerAgreement.txt \
    05e8d289435c3e18c053cd145ae769f01ec1264c541c7317b3d5af71ffc3742c MeanBoundary.lean \
    755dbd5aa072b37aac83a686c2ecc56f8c8cdf4b710999f22d4628d556caa01a AxiomsMeanBoundary.txt \
    9fe36098bfdf03c21df7d2d73a29a8a68f2463c60f8875aa3f0fa6f7972e863e RootMidpoint.lean \
    5ac66f2b485c4139a815210f354abca2efd806799f88ceb976448201852071a0 AxiomsRootMidpoint.txt \
    a52037e288355f491c50eae0b8534bfbcc2ec1df1da99dc8f833ed60e06e565b prepare-power-reciprocal.py \
    8b24815b7fd9eb330327b6f411fc91eb9182229f7498558b2942d6aeba003e7d link-power-reciprocal.py \
    583df29a2296c672fd0b27ced8ca9c6c3d796749b8108f6e1bf4580b603eb1e8 PowerReciprocal.lean \
    b711ba858a5c6dda669886c36424b22602e649c0bddad025581dcb7fdb49e168 AxiomsPowerReciprocal.txt \
    cf0274a2b1eeaf9e9156948991e2bd00304bedd774158ecad3b2ed7420aa962b prepare-power-assign.py \
    4dc0b30169b213482f22a212e22a6daccb5238c52329d71f647abe435c74e6de link-power-assign.py \
    adc7a899d4ef9772e60040641d9340e679a369125560d4623ebb6ed6e04f7355 extracted/PowerAssignProbe.lean \
    c35e2f8462cd4b283bedd9600d5843a5fa5b579af0540ad305e1817fca02657c PowerAssign.lean \
    8bff5dbdb183be82f7a272ae245b3ad67757897842ff511a45860da32fa54e09 AxiomsPowerAssign.txt \
    7a11202fb047e2e087a6092a14ed31cdcdf46254207e2adb77edbd8c1c8f2901 PowerSubtract.lean \
    2fdc5ec4be32f3d33eb611e31b7023a5bcdce656655760395f2b60ff3ac17346 extracted/PowerSubtractProbe.lean \
    b03623b5254436711ce002c7b394b84aa925e9a32e1e7f8251e0775755290191 link-power-subtract.py \
    acde3b3e9635218a0ec3a34a17cce4789c2286a65ce542e772339713ab14aef0 prepare-power-subtract.py \
    0080754b5f4d291222fa6fcfda0589cfec7fab1c3c18889231509c49736855df AxiomsPowerSubtract.txt \
    90173c430e02fd90d6b33ae7b612fd5b28df2ad6ca5dec37ca0609b8280f1e2f prepare-power-digits.py \
    c9587c118091e40763e9eebc6c81d417f46181dbb07fe6e6f3f399b9c9bf7437 link-power-words.py \
    5d888909d5932f81787bac752659714641cf4e603f90a9368c263e8eb13a5a0e PowerDigitZip.lean \
    915f41b99ff2212171916a6ada070a3ed6150f1d85400a6799094ebc797af69b PowerDigitWrite.lean \
    5acf61a3517f588ba6dae2081e8114a4427c15a3081ed5eb5d4ec8438906f8c4 AxiomsPowerDigitWrite.txt \
    b29f07c6d190df064bc610ecb2d8df12f229011ff3fcf23e65fbf3e181981c88 prepare-power-endpoints.py \
    d99320ef3e66deb26c055703be80f4961e745c403662aeedadaecf5f0ee38b34 link-power-endpoints.py \
    c463dae155762444bcbd269a1e1464a568b1ea52117ce463b9f79d8c5d4fd2fd PowerQuantization.lean \
    5c57946bcddd51b115859bd2fae72f91e64944b463a60719b88fa2ac93585d18 AxiomsPowerQuantization.txt \
    a05462ee5fcccc6870d4d9e496eedfa6d3ba05d16917b78804a82f26c050e0e0 AxiomsRoundedPowerDriverValue.txt \
    9bc59e10b3c2d7ab0ff384a2b2e23c1b36dff3c73689fb771c50c46b4cce7b11 AxiomsRoundedPowerKernelBridge.txt \
    74636626d3e07d98dccffa85045b852f14825396a8f06506f9a981dec64b4580 AxiomsPublicSum.txt \
    0f4ee2f0fd5e4a0f6a996aad653a1f67d48b28ffb38039b230eca019c833499d AxiomsArithmeticPrecision.txt \
    5ac1167b0e606674591ec64c1fcba505a3ffcce70159f35648d193d2a07f15d0 AxiomsMeanPrecision.txt \
    340690eb21e9782101922160517608cb68e6e4be80ae757848bfcf843e2b61d7 AxiomsExpLogShared.txt \
    b2c3f219cd823a56ebcaad1b14b08f2f220c2cf006eda64da37684e2a3be2ec8 AxiomsFinitePrecision.txt \
    8c6407a1eb6cdd0f3e07a78f86760121003828b38721c672e1ebf5c855535dae AxiomsRemainderPrecision.txt \
    7e5de9f14885f71f1ac87fe51c8502b98f7506aa80337a28c0b8921e335924fa AxiomsDivisionPrecision.txt \
    a501a12ffe36813aa4b6ed74b6ee240a1adbf71701671ba24b0b7a7d4dfc91f6 AxiomsRoundedPowerRepresentation.txt \
    52123c22e5e637be5e98b7d6ed5053abbd87f1a65eea02647282dbd12fc1e247 AxiomsDeviationPrecision.txt \
    01344031d5f970c2bc052e3041c2c594f233efc3201233c8c7a7ada0bc586e3d AxiomsAggregatePrecision.txt \
    18f19dc29fd466aac76b6f8932fc40699484f64f117616efb42e7ed6636a540c AxiomsQuantizePrecision.txt \
    d0bcaad9a5bcdeeef80ab9c1c78c23d2ffd2a6444768f6b1a07f8db00e31bb54 AxiomsVariancePreparation.txt \
    7670cbfc6bd4afe2619ee60b643368de81cc33e52d1af7f0133460f955e2947b AxiomsPowerAccountCaller.txt \
    901db48ccaaabce489042519720b56ef6b2dd094c1141d9ddcfd85209334915c AxiomsPowerAccountResults.txt \
    747523fb7ad27cba5f698bf9d9584682efae34551455d37dc774cedc9fb00523 AxiomsPowerAccountSpend.txt \
    77c860a70cd70f78434dcc40b48437158603355baf38af1241c40952e5ce2cd1 AxiomsPowerAggregatePremises.txt \
    aa037412d7debf0de4607b75a29ea2fd598b97204592166cad047e640f31a079 AxiomsOperatorOperands.txt \
    e419348833389ce7e975fa89253ea6324171868bc93e9c24738020c8d14bab0a AxiomsIdentifier.txt \
    7d0bbdf42b9c0d9f1171e73edea458ef231cd3876a775c4a76ccb27c1affc8dc DecimalPowerTable.lean \
    e972be49684fc41583286697b4c8db6b44c064b480348c65185ec495232bbc5e AxiomsDecimalPowerTable.txt \
    dee706525b279c41f207acf43cd4b6fff7f7004213d68052d5f6f5cee7300cef AxiomsLimbDigitCount.txt \
    2205cf1a6ef2b60a43653c63a94087e227707cabbfb97505adc126857dde4108 AxiomsLinkedArithmetic.txt \
    9a951f518239ceb6f7c5771a7f491a3fc59d66fcd4f9116f13b3c5d9add23244 AxiomsPowerBudgetInputs.txt \
    edfdf159ea9011b2d3114276b6aac53db14d6981530fbdb7f6b989ebc675eae6 AxiomsPowerBudgetOperation.txt \
    1d9c6bd40d733364d89663b1e3062053ed2f2beda3790395c64c4685f3a74055 AxiomsPowerNullDispatch.txt \
    12169bebb7b407b2c9648c06b7abe910edffb8aa671115119ed12b6aba6b113a AxiomsAddTo.txt \
    92b37eda435a304305e48d4e1f5a42b881932f0541b45fca9278c0ba128a9323 MappedWords.lean \
    5e44e42aa1d69b935d08cad4395f2846c28f65b319f3131e3219af7c2f44448b NamedPlacementIter.lean \
    7fb514fa1ec9a6cfbaf52a307f03288912ef5bd7c63fe7d0b4b1bfcb16858f01 extracted/SignedAdd.lean.in \
    230e4760ae1b50ae4010bf613c4da2bd8ca6a3ec3bdaa134e24b35ff2cbb3a72 LimbTraversal.lean \
    76aac4f2c9c7d0e0a68f51bacfacdb12c67bcddc741943ea7cea058c45f9b76e AxiomsLimbTraversal.txt \
    a19ab121a15a7f94f69c293e0cbf76d72c5832c214cb36ce7a2b39b1afe7c77a SignedTraversal.lean \
    f1a9e16fe542ed9f2f19d82ebc051f4f631025d0728d8eef343555430a342dbb AxiomsSignedTraversal.txt \
    08ae8966a36527317073b43c89867c954ae2b8e6576738582735c66a0003f247 link-signed-add.py \
    50b39d146d8b6d30b8a8845584f6259e93ccb74bc22036ff358326a21aaf4c33 prepare-signed-add.py \
    c94a05acf7bc752456cd407b6585fbc8b535e8a35a70d1a43cf26783fe410021 OrderedWords.lean \
    68667a648268d2217ac7091a3a6d3cd9438fcb107313bc70aa0a935e46473979 extracted/OrderedCombine.lean.in \
    65d4566b181021a2cafb2fd09be290d656c187eb44944ee95a8d6ae1283e6728 OrderedTraversal.lean \
    06675f4930f5ec7eeb21687e377bb42e16929b1576704298500f12f7789801b9 AxiomsOrderedTraversal.txt \
    f38b9b5a719ebfdffca54d5443443bfcd1b889b0fbdfc163b24a15955f8136ac link-ordered.py \
    2cea907a418f0d5fa08cee931e10771be0c118e522aa94f37f93e034ae6f6862 AxiomsAddToSign.txt \
    a2dcf90b00a8b11d4bc7699126e45c6ea427508e3b33809a03bde1c8261972d4 AxiomsAddToWords.txt \
    24b5241fd888cd4a199d223b2d9986fa8d9a315dd48b8e0e24d07bd632699027 AxiomsAggregateCalls.txt \
    d3a857489f19104edf5f26ff99777f38b2cbbf4d3e588ec73688c606f912af04 AxiomsArithmeticClassification.txt \
    289750c00ececbb733c2a44055d79d1c1e1ca4a7c9a5e4682d08f0b31d713315 AxiomsCoefficientBlockWidth.txt \
    9e8d6d5266abc60cbbc30e4213d7448ce8de38de16631a8157b567a0f1e41dff AxiomsCoefficientWriterAgreement.txt \
    37ea90d87b25601162d606eb01390520b290cb76ff3c9b054805f49f42705f75 AxiomsDecimalDigitCount.txt \
    f1f5fde7ec73a0d2fb15a6b70be4fc73629ee0908d87e9cbd602e21253fe3d28 AxiomsMeanFinish.txt \
    1b0de8dbb4162a4638cc8c0cbb36ede1a13b66499acadfbed5ca0cf5ce7e5985 AxiomsMeanGrouping.txt \
    eea6908327d42a92280593924def3d05131df8a06c21f45551fde5ac3d589ac4 AxiomsPowerScaleInputs.txt \
    6d423a7cdc0319ed23ac3672b8e9f786c6eaa1eaed8e50864907b31dc584ca9a AxiomsPowerWriterClassification.txt \
    a64948f9640cbf4ab5dc1ec44a3bf27619357c8d7c10bab4b2c3056bd79a1e29 AxiomsMeanQuotientRun.txt \
    a502516edd3d108f82c1ea6cb22f20d9229189e9fba81c2ff5268fa7e2aeff11 AxiomsSignedSumAccumulator.txt \
    898e0b4c30c006420a91dfac086e5f19b60cbe67386aaa9909187fce320c0647 AxiomsSumAcrossBands.txt \
    05b37786547f9fcb61474f307d32783a2e3d8770282463cf98544d08a68d0f74 AxiomsSumBandFold.txt \
    437a3f902189f5a65551aa8e724e651651334a47ba4b9bda9f4dac657a20225e AxiomsSumGroups.txt \
    75f7ac1715749330eac51f3dc92534f5f1540db70c859559cacfb335332e7469 AxiomsSumSpanRejection.txt \
    9d2c6dcd800b78ef5000fc3fc2706227a1980c6c75981eecdbb6aee89959ad3e AxiomsPublicDeviation.txt \
    e26867cd3ae19f61cd57291ffd0868dbb02263d3f7cf09a0f923a249b6ff7f5b AxiomsRoundedPowerLinked.txt \
    e9394877945069a05b799f754229f451e69f0982a3bc37a6588d076b3fca0a26 AxiomsRoundedPowerOperation.txt \
    aefa7ba1f4f43c194309b8136939f83407a82f4209b7ccd010204ed44aaf3289 AxiomsTranscendentalCaller.txt \
    2cc4f071379b41780ee62a0582024c7d61aa366b6e5222a9043d7711cffb0f28 AxiomsTranscendentalEquality.txt \
    898596be726ed8abeef4059d530151383baa4e7a9dcbc7e88fddf114caeaa5e3 AxiomsTranscendentalInputs.txt \
    bd3089a42eb6ccbaa3ad5f0f90b4a8edec3c1506cd10563c3a46843ac7b12283 AxiomsTranscendentalStorage.txt \
    b5358cb39aacca49771dc70b60589daeea27bf8d1773657c7346718c78a46830 AxiomsVarianceIntegration.txt \
    06de6c72f38c83bf45f9dccd0179b8e390530c0daa58cb6ee46f4e14c78d2289 AggregateTerms.lean \
    f7f9bc2fc007060abc6c3e29e38308406a1b4c8f859fdfc8432be51a496286ae DecimalAggregate.lean \
    f6f7aed623cb1f397d22a6868607f910ec85738baafcc60dcdd74cd7884e00fe DecimalArithmetic.lean \
    3efb0bc18e1b82f3dbb99fc93e684e6049114b6d30034b527a1f5614eb8d1649 DecimalClassification.lean \
    164ebe3e5c86ade5204332fea2e3366e4f707f179db50d617b4e3a422b582f55 DecimalDivision.lean \
    4d98ff9f11b72cbe83e1d061a50dafc7dc3fc25e20903a5468712579f4d19d83 DecimalMean.lean \
    fcf8e12a09e3a3acd63ea9a92560790bbea78ea055598b82573f856a2b85beb7 DecimalPower.lean \
    970eaeb86dc34bde96ee595f855d16392ce7c4e20f06c999ab519f10dc5629fc DecimalQuantize.lean \
    28e6622ddc2dbbb677c27b749167082610418951bef7eca1db2aad52e31ba518 DecimalRoot.lean \
    41ab5684c2624fa9ef26f1dad54d4b70a493f8123a23fbd8b342bacdf9d16c62 DecimalRootCaller.lean \
    1ee322a3d73ca597a54c1afa2d8b13eb3b8944597aa616572004f232e0624a0b RootCallerDigits.lean \
    ce1637ac1bbe542211602df327ac21bf0ddc5829ccd23314a659c3d237d2702e DecimalStorage.lean \
    fbba2b9f21bad1cfb949492e1ea9a242a96762788a133dbf2739d8602461119e DecimalStorageChecks.lean \
    e962b193cc6cfdac7b110e68c610a0ed3afb751ee9af04f4f6d3688a3f690c54 DecimalSum.lean \
    ea75b08d05396ab8f55427dfe5db086ca650f850a949c5fb3df6552f893c0d2c DecimalSumSpan.lean \
    e89268ad9fa06714165628f9c7f719a865f704244663d415540aa1b0b3e6485a DecimalVariance.lean \
    fca6a492f31a155ad12a868959c548dc7de22bd2d8b88f01f59e7d561e9f1b14 extracted/MedianComparator.lean \
    ae6fb7abf898041a52973ec732320240eb6fe8e671cc028ebbe2b0af03a95526 MedianOrder.lean \
    1e4027ab47f761421448c795a3cd35fd074a9e16d01e84f8c5594e566ad50b59 MeanFromWords.lean \
    23a37edcd81053781b93213822c44faf26cced3ca389603f7f95c047a72a084e AxiomsMeanFromWords.txt \
    ca45e1d379790d76725df4d431d1beb7b373876b8cb82a4d5af8b7e7b55c05c5 MedianPair.lean \
    55fdea11cf51dd7c8765df161de3e5582caf67cf4dcff7753a374d3aaa4a7b4f PowerBudgetInputs.lean \
    b9868e9f9e76cea0d6b7a76f27d9e1d892650c78fd07b4756521b77a8501e274 PowerBudgetOperation.lean \
    f1495421e2cfe822c8977f2100462ff7e1c7cd64b08700b41e99edae365dd70f extracted/PowerDigitsProbe.lean \
    6c52fb999bcb595c988ecf3fda416d878d807dc8b1071fc3b262a7fd13555a7c PowerOperationProof.lean \
    e4605dd12335ca3dd415455ebd3432fce540d8db7ca55644d7b5c63e67378562 PowerOperationSpec.lean \
    aa65634aa8605da86aee64e2ebe449bbe95fe6c80724accc4e839b12eb19882b PowerOperationStageBoundProof.lean \
    b1c5262c3e8014a1f1069a95c840966514cec1884e353794f635dbebce9d6660 PowerOperationWriterBridge.lean \
    9963457e28be7f4095c937bcc7b7547bb2666485206a6dea1f497c118e702f2c PowerScaleInputs.lean \
    a1ba6b02ecdb5c7f1c4d38ca8910c57242cb135d9ca17667dd0b819262764ba9 PowerStageLink.lean \
    721dff7b42bc47de562136257d576273c0e0bd6136fef3b2f8badc5ccfb30c1b extracted/PowerStageProbe.lean \
    e568cffda58edcf905dfbdbd82b96bcebacfa87c64a1cdf6a5ea196fc2394b60 extracted/PowerWriterProbe.lean \
    b0a9ac450650d45eda4d06a5ae99fb3d8794fae5f49d8b815088005848e7409e PublicAggregates.lean \
    a726ff2bf8c8ce8debd28584b417c32b9e19030a4d50c8f40397431a673aa278 PublicSum.lean \
    20eeb084b336c6f51345843b162e88ce46ee624d254893ec56be7d78dc2e13ba ArithmeticPrecision.lean \
    900be0258a2802525ec4da237de7efc3be90e2daa064854f9614cb5a2e365225 MeanPrecision.lean \
    e518028621d4454a3a88da380a050ad3fc5668504ea83d9c4a86adacd4b1a566 FinitePrecision.lean \
    5baf84f1134c811db08736a8a59a83da31139ce6f6f2f3d4bc15c970a1410780 RemainderPrecision.lean \
    2e154b2a8dc326527f200412cb55ee653c378de19e928eb13054960ec3f438df DivisionRounding.lean \
    2a2bb967df39b295fa24454c5c4c322685e4262973c356cd0dc4d3d7cc0f15fc DivisionPrecision.lean \
    f28c6b936f8b6f401f4f546148e8c8d04151ed8754723c76e16de60d9c596e85 RoundedPowerRepresentation.lean \
    808a4bf8c187fdbaf8ec8f47669be4411791b606758518d843c6c03ed4b9932e DeviationPrecision.lean \
    9d627542d5d25796cf688bf04c044e4382bd1f3dd4803b22d0537098dc987443 AggregatePrecision.lean \
    0d47bf11c03fd608907d7823a7965ba69e8ffe2585590930256369523c4d1577 QuantizePrecision.lean \
    f01d1c5a108097a0ff965b028750a6607c3e332a8ae50f170299cc11cf270caf TranscendentalCaller.lean \
    bbabcbfe7c2d2387251403733e3aaa3565e1b8be9d21783915e43d13190061fa Identifier.lean \
    1eb9709f1c27b46cd184f08df39fe330f433d42d7998ac96027fceef4b3ccb1a LimbDigitCount.lean \
    47864f60e418e9c1890ab9f63e425bd9341da5573c7301001e87d79a5aed622e extracted/OperationBudgetProbe.lean \
    04c92ec45a7068944fca9e96cec1e480eed9b5a86efdc984ba155ca7068a8401 extracted/LimbDigitsCall.lean \
    4f508accb6672b2a4c716b3e8645363e5ee698474931a742a0bc07b92b839e00 specialize-decimal-blocks.py \
    d31fc0f914854432e3f0c7180668d381d6cf059b1244145dc64ba4cf86d7b4c4 LoopEmbedding.lean \
    33caf3763be40eb2fa0a63c8a5073acbab14f4612ee3e13a2adbb591037cfac1 link-captured-writer.py \
    b91502780168ec50fe0feaa07cf572457617949b77fe1e9083fe623081c37b9e extracted/CapturedWriter.lean \
    e06bfec2eba63152a3913f08906ec33d841cedeb69848034fa5e7ce168f8734a WriterCapture.lean \
    c96e05de210409df786cff81085ae86fb2ed089fd154518097f4d1f8a8ba6b62 AxiomsWriterCapture.txt \
    a240aff351df08cba7e68a8ee63fcf406e1f345d80ee0865b4c08130550f0588 extracted/IdentifierCall.lean \
    f6fb1ff8e193792a6885da373775567deba032b4f091049c6a4c56c60f1c1e0e extracted/TranscendentalCalls.lean \
    be706d7e009775e49a04e98129d0f26ee3f689e127d10cc0859d04b786ad26ad extracted/VariancePrepareCalls.lean \
    9b22fbabc19feb72f5c5b5ce571f67020fe82c2ce455e3f42767de8ab470367c extracted/OperandCalls.lean \
    6b9100338683014c161216090c90eb69a694e45beb88dc2bd3a2e66efc5f44b5 VariancePreparation.lean \
    5c64b2859f6b7b85ad2a728246d25a26c43de6e664f821b3f4c80e26f644903f PowerAccountCaller.lean \
    ef811e15a1139ad7de17222f46d8bb431242b094cc6d030231e1de3cbac54ef2 PowerAccountResults.lean \
    83cf2119eafdcdaf099cd339204555f0a6c64f06c3ff94a81cb149c1eb7e0dfb PowerAccountSpend.lean \
    a64709f27707ad8543cad2b81cf649d73e911810c095e5cd9e3c481b2fb8f4b7 PowerAggregatePremises.lean \
    ea22b12acb0b660a26784ec1f39c6fb53aa85f909a09f3ed6fd93dd394bd22f2 OperatorOperands.lean \
    7fa4b2c9d8e3cba048d54619bd137dc30dd514dbba7707d98b7f364eb28bfde1 LinkedArithmetic.lean \
    6309418804445885d70526b9b435a1e9b7e921eff8eb43391170da0ab8c706ff PowerNullDispatch.lean \
    0d10f38de8e4a063d835eeced888ee714cb08d8020e6f4cfec00d48a0446ced0 AddTo.lean \
    624662784bf3527bab8c228ceeec80c8ff680cb9af7690ca7263064675bcd5fc AddToSign.lean \
    71cdaa9839c841c4ddc48ee1a17a9e4258fdc861ef305877c10849418f47cec0 AddToWords.lean \
    8e465158bcb67288f1d83933a3e6b6865c9b5afaec3c3ee2a886373fb6980477 AggregateCalls.lean \
    185faa526dd09213ac4479e685bb34e164efb32c835b324af4caa3001e0854a2 ArithmeticClassification.lean \
    c7033f5f40d9315fc89992346ebc2b13ebe43614e0a0cafb14d4ddc775499429 CoefficientBlockWidth.lean \
    1a0d2276fb5b79a2babf864f6c47f602da5b5f63fbe36cf58a45ae1533bd4f81 CoefficientWriterAgreement.lean \
    003e2f42471627e3eec62fc7797937068a01d26f53fd21689424234b1dbb3358 DecimalDigitCount.lean \
    9495094fb211e809aff09569cd3afe43fd6d9228a98fca6c008120e7e4efb97f MeanFinish.lean \
    476f35d5f38039ac229494adacbbe2fd18263997bc2dd4f1a73a5efc07391baf MeanGrouping.lean \
    0bd9d5797aeaff4e3a0b6c75fe9eb1625381e9fea18482001d9c6dd101fbacd1 PowerWriterClassification.lean \
    1780d370a67a0e0ece45df7f9a1da254f762469e0a18b8b1c16ca99bd401ffbb PublicClassificationWriter.lean \
    de71f68d8def9d482a42306436a14ac8fde2e9b3bb5814090c19eb9bf492ee2d PublicDeviation.lean \
    f743ea84fb41c6a2fc62a04e439469c4cbcbabf0f4495279932a3bb203af7bcd RepeatedSample.lean \
    a321ad15e9596eb1a62c35dd9b60934a8ccee327ac82bf6ea17f6c8617a10da4 extracted/RootCallers.lean \
    a81d02ac15337a654b60b523cb6a1c0b138c81c5a0046e35e834fecf120a0105 RootStorage.lean \
    69b85c94e4468ca32f88737a4121328be70c59edd7f11c0cc7c87704eff101b9 RoundedPowerArithmetic.lean \
    b618a8e4f1a2a5f75d6b7848715ede841b8be3701e1f0217262021a2b4d55629 RoundedPowerBracket.lean \
    6a8e3b5945ce0c69a3ce170104988ab76f29296c5b9f6c86110590f7f0e4fde9 extracted/RoundedPowerCallees.lean \
    1c26d1f7bd8bbf5d04b1639b06623d045a9009a45c71d888457167ec4e169774 RoundedPowerComparison.lean \
    0be2b8cf6c6f85e7b3934eba3a543e6b22cc10f62ce553199870fffe4a8dc8a7 RoundedPowerComposition.lean \
    a55e8f4a31fc9d8b09acf6b2401deba9dc2d1a114e675184250e4359426ef22b RoundedPowerDecimalDigits.lean \
    fa2a6432dc5837da1a68ecb738f414ae7e1defd2add1d469f625055a300fc82e RoundedPowerDigitWriter.lean \
    aece8aa0eb8ef3469850b879b944cbaef27301b75c9870300678ec061cab35ab extracted/RoundedPowerDriverCallees.lean \
    5d38c3ece868513e16f1e2a8a6dcc3c2973c208f075cc1448e389cb04076ed46 RoundedPowerDriverProof.lean \
    1a541e16d3a8e620acad1717e8b4f5fc62ca13f072a5b519c80fa270239188b4 RoundedPowerDriverSpec.lean \
    335ee5a20ea36b5c53d29e915668a0aeb56c243d28f1342d0b1d1e23433dbb5f RoundedPowerDriverValue.lean \
    987604bd94aa96e0182714d4f24db4d3acbf32c9b6c3bdd57d3b756cac10b512 RoundedPowerDriverValueControls.lean \
    134f454fb91ba4ed8196197f4cf54c57821a67e342df67f7b93760069394ab48 RoundedPowerExtractedLoops.lean \
    5e372e3331949f53ca8e3db370e473b5d73e35ee021f03ad26aefd6b6d9ea11b RoundedPowerExtractedProof.lean \
    c7dbbc69a2ba76ec0c4c6ed1625d8e27398b4e35595c4d87d83a62989e4c7a40 RoundedPowerExtractedSpec.lean \
    2fde53538a68b6f6c597949e56ea210b7f014dfa8dce90c4eedf2052e71e2afc RoundedPowerExtractedSteps.lean \
    c53feb24117df06e1e9243b4f3f1fffc9a91408b0a01bf069eb68a605e4d9ffc RoundedPowerFromWordsProof.lean \
    c72f95be2c5b4b23d8db1290d1c023cfa30a8f14dd5c8ebd19ce5317a52e1819 RoundedPowerKernelBridge.lean \
    bf293299ffe19c08355e08642a2cf4fa2ade137f5ae6e065c615c3cc1abb48da RoundedPowerLinked.lean \
    b2aef9c48c217d034b5e45d69f680183ece067163f0628efdfe40f092eb08215 RoundedPowerMultiplyProof.lean \
    93f6a5b4d4cd048d5ae6f90d4e37bec80f9ad208a9d0c4a155b229e05d7aaa4c RoundedPowerMultiplySpec.lean \
    68b7aa6e06f9258f4fb68c5ae028a236749d57a2431a84b7f18086c9ad1739b7 RoundedPowerOperationCoherence.lean \
    208c7e9b4a018a4efe6f802ec8ce92d46adb27163ac8fed04d478747e87db99c RoundedPowerOperationOutcomes.lean \
    84a056efc83fe3ed077bd2072f540b987200f8b20bd475acb752d06bce1e0820 RoundedPowerOperationReturned.lean \
    d481d5ce0e18baf6c4e43471a0dfa1bafbde3d65ced872511ec40bce92e62e46 RoundedPowerOverflowThreshold.lean \
    46d7a1a6afbbe7b564b252dc245fa8b03aed2d107ea0656241ddd48c2e11817e RoundedPowerPublication.lean \
    135683135b2528c333e189e6411259b5ad1c84a5cdc79564ec5b4cf3da66b85c RoundedPowerQuantize.lean \
    f7ff9e642d7e2a8cdcf46bcee7bd807109832e1e45eeb5420d9af54902344f89 RoundedPowerQuantizeProof.lean \
    fac4b31de894f0166d018769accfc167c4ba121ed8f9f5129e1e3b0d276cfc4e RoundedPowerReciprocal.lean \
    f4a96bf1ffe495ddd61376f132bef0757f7f696007ee39a5e08d43b2decc64a8 RoundedPowerReciprocalProof.lean \
    bec4abefcfa84002c3f143461da5a01473e9c6be436dfb8869f2e7b5967d3b28 RoundedPowerRounding.lean \
    fd7e378f649c7ebc0481472417d49c55c7560c41a48faad694edac51850461b1 RoundedPowerSpec.lean \
    a69ec4c7c511ef882868c30be3fb46de188ebd554a0f4c5f17146494b3890696 RoundedPowerStage.lean \
    c973afd1c158133bccf429bedcabf5d0de1577574d00a533e21c9ff8a8a752f5 RoundedPowerStageBoundArithmetic.lean \
    b6de15ea928fb35298cb28ffba2a19665ac5e43fbdc69f988f43772dadfd2a6d RoundedPowerStageBoundDigitWriter.lean \
    32fd4ec1cb05d6906d7b92e026c5b1d17f981c73e6a41df597f13600981af32f RoundedPowerStageBoundDigits.lean \
    cf298ca08d7e7649f0f36cca1692698ad36cc05efd79173d2caef3763ee2c597 TrailingZeroDigits.lean \
    b8b32beb6d66539ee436929b26abdde9527fbac00be5f84661d40e4b422ed927 AxiomsTrailingZeroDigits.txt \
    0970a8eedd420fe50678afefc7acf8a03e4e84f6b3824f49ee6af5ddf3499570 CoreByteSearch.lean \
    f473daa0958d3d782f4174e5e08a96c9bf0aaf68c90ba0cc9f32b7846c7a7351 PowerDigitsByteSearch.lean \
    d1495815a8b17d535385ba5d165a2d9b020786363fbb923c0044089cb24fa657 RoundedPowerStageBoundMutationWitnesses.lean \
    d2d2c6f1dd1ab01bc784190a6492807b5e0c07ae8777afb06695c5ba27aefb87 RoundedPowerStageBoundProof.lean \
    af86c32a9c53d7b4951f52a607b81fc74b754b44c6c47d1667a1eb19c60837f2 RoundedPowerStageCallees.lean \
    d9cc38a247fa7226d5b42458db610b3ae7bc3bc325e86d1cd298d24caab70a4e RoundedPowerStageHalfEven.lean \
    b21956864a7f789cb229cecf9e5bd03f23a0f0ceaf9a9b4bc6b07b32bcffb12d RoundedPowerStageOrder.lean \
    8db32599b35e2d5b83b0fd0139b4641445a7676759d147222b1d39e12892e27b RoundedPowerCoreOrder.lean \
    8c40789caf84816067f2119b9d14e6e52fa2c939f3ab03f36ea04dc31ac5d330 AxiomsRoundedPowerCoreOrder.txt \
    e5db88b35fbbbef727f14a319532f0e93a24f4b39ab949376922db00121b2b93 RoundedPowerStagePadding.lean \
    d5ebf7e4fb3e439248145ab0960a95a110fd51a21cd307784183f56a083935db RoundedPowerStageScale.lean \
    2eefeebf6a19b9fe879e3cbe5e9f8cb3fbe5c71804a83765427b496997a6269f RoundedPowerWords.lean \
    7701bf4c56b39cdd52c8ed3a42d8c4439fd1d74d0810e3ae2ab2535ee2b10133 RoundedPowerWriterBounds.lean \
    b967faf01d204b3a2601d792aa5aeb7e32570020326cbe818171f8aa8b071e50 RoundedPowerWriterContractBridge.lean \
    dd90b4097cbf2b8cd6a75582126dc28ba38905f8c8b38b6789bab90da3a62e2c RoundedPowerWriterCore.lean \
    5216301ba39f99c086e42cf41fc89e37b4fcf5c217241333db48c992160248b1 RoundedPowerWriterModel.lean \
    a4b23b090abea77e9b8c334874ca33613a4a6fcb3d27c9896d5892288fcfec5c RoundedPowerWriterTop.lean \
    5b394c4d16f9cb50ce0bab5c9c03f05cfe5d8a6f3f95a2b9b0fe2c8a65e3b9d1 RoundedPowerWriterTrim.lean \
    a01b7a1e01dedda92b0cf14103fc3306ffc784a2ebec57b87e16fe58a52a9f83 RoundedPowerZeroThreshold.lean \
    f702b81d8fe70b09268d9ae54998cff3cfd48e0e6761fe7d3001cff30adbf3c3 TranscendentalEquality.lean \
    e31abf112e4a6fdedff596ea0529a9aa9a34ce067bb62ae35fb3b5a0c99bed72 TranscendentalInputs.lean \
    4b97aa8b52b9830350a94d89816143033011087daa8729d517dca3df04553a7f TranscendentalStorage.lean \
    f8b0e15a52f5b8a170229e9da116a5dee912de85e8fee1e04eeb0f47d9c9291d VarianceCalculate.lean \
    33993a269e6f8cda972a604a134bd4bdd68bc1e85aa7120605b513e4fddfc710 VarianceCaller.lean \
    14c0b41240dc309aed65a995ce5f6ae9bc7b855940cdd087198c49fcdb5428c6 VarianceFinish.lean \
    14b1d7a50e231d680928c329055ab98dc7598c38df479790d0fa0ff601015b30 VarianceFold.lean \
    33dd4205dc74b724598c4ebcbafb338536c93011920ae365f90e831853e38624 VarianceIntegrationAxioms.lean \
    8e5d5ca4c4cf428d1f987d1880d265e156fd44838bcfb22a517714751dcbf3d3 VariancePremises.lean \
    c4ef840360688fc94c6c45a6c00d9e3e8711366ce871276991116e7d51c0bf98 VarianceWords.lean \
    f10985f6a3558124f0da76d66dc3fbb0961555e58eed50b074d2dd5bb1d4a886 WordDivisionAgreement.lean \
    24b22c634529d2688f25c37446daca065a30e4e9b9b10f4d062ed409b7f59af4 WordDivisionArithmetic.lean \
    dcfcc7da4e855b0037d87ffe0632e7f687f7de9a73680692c667641d2aa5fb20 WordDivisionCallers.lean \
    592c106dd8d20671bd4cb2a22df279b2288e93ebb39ce33718fb9c53616c176a WordDivisionContracts.lean \
    81c8f3c6ff57e62b3417f691f59302fa7824d70234e4c1351e9beb8957f0bb30 extracted/WordDivisionDigitExtract.lean \
    d9ba9f935e52ff8c23412eda5506e27bdd78cd58af8e70a3d8c24bd70dd6c927 WordDivisionDiscard.lean \
    066e83c964e82cd0394ee66578984f24b66fb587d787fceaaa63722f619512bb WordDivisionIntegerPowerContract.lean \
    42e737524ca8194b554847e10e453e84be16919bda7fe6f8b3257dd4d351ab57 WordDivisionModel.lean \
    0d2298f45bd550dade2f2ae11bb0e7abc78e0571172750759d64726a3af008a2 WordDivisionPowerWriterContract.lean \
    18cb6fa1793f56dbd4553ae612b7e010f7e6b63a2cb7323a65631621cbf2a789 WordDivisionProjection.lean \
    69ba2b4f1ea0bbe74596af2eb548795e7c4ce9fae62cc3de70d9973b2024ebd1 WordDivisionQuantizeContract.lean \
    be2ac39172ef44d65fd40d1ac255049bb69c148194cb95f3f20119687fc582d9 WordIterLex.lean \
    8e171f8b2755af3cc1e899ed25d0b00f52a90b6aa238310bcd0ff5f2042bc386 aeneas_declarations.py \
    25ab0aaa851ff8df8ea23a5cffe39d539337e997a275a057688ff2a31c918089 llbc_digest.py \
    ddd9ac94aabf9930178088f2cb872811403ff029a8247a37aab2fdd8cd41892b check-root-calls.py \
    5671f14585e5798aceb80b006ab797070b152c9df7ede0a61abd60e2a6776127 link-power-callees.py \
    937bf52bf4c84828e92486f0400d7275aa6f11cdf617d94f635e68a2f034b38b link-power-digits-callees.py \
    611a955d85515f09f138fbe3173612e7daf4b02caa4a88a32239a0500bb038be link-power-driver.py \
    cafb1eb8bd93765b226657e1a95103977994bc34a7dacaf8e10ed57c87d79a17 link-power-positive.py \
    e4ea63f0d0c44524895da1a8a560a927c603b6446d2b1d15ca1e43e145b06361 link-render-public.py \
    3c5eba6d315034373bf696f71b6b5bb6881703ce4f8fa5f0bbfade6119c42ea7 link-power-stage.py \
    f68c4b245f839d0f6da152ff451f94e5da12361e782ca048a2195e0ca21a41bd link-power-writer-callees.py \
    e52d0aeb03c1e28f4a24b3a0331cc55bccedf44224fb342261386027a4be46a7 extracted/PublicationProbe.lean \
    b30a33afda8f22d07850c947d2c622f5edbd8f04572b163b7e47ae4d8bda4d90 ExactPublication.lean \
    aa1c94bb336bebc058a202411e7f8b4027af0af9f266cefdf3fa2143cd9913a4 ExactOperatorChecks.lean \
    af90a389e41aaf3a97370609ced77e3bfc7fde0972638e0e82a459651c0be034 ExactOperators.lean \
    ca939128b3d8c90a6728d270cc3b4476f9d7d46a713d3d13fa82451893e06a79 prepare-exact-operators.py \
    679ef7bf7ef59df0c2b14e7a341d76e58393447299687297c29327529204421a AxiomsExactOperators.txt \
    895eb8a88db557ae42f55bdaf18974d1733ccff4ec539a811934cc582810cef8 ModuloStorage.lean \
    21f94094fcf131a41f4a4b70ec9904d70816ab69c7c81855ee1d14c83496bc3b AxiomsModuloStorage.txt \
    a390431ae03a277bb971971a4cb8376a96a80029c9aed6882e372502053be376 DivisionStorage.lean \
    df55b46b56f935d048695cb671a1f027380a1e8c27d1403cc386a7da4bd6d99a AxiomsDivisionStorage.txt \
    93457d192e2bd2d2c8436292831b5f7d564d8bc55e1e6b60eaefd0fa00ae9c05 QuantizeIncrement.lean \
    ac47e5277e77fab9ff8566abb9285bf184ecb1e9c0ed2ea06da0a331b1c6ec21 RoundingStorage.lean \
    5a62f5f1078bbf535e4f55278a47fec16c899fd7669044741bf4be7e033e02e2 AxiomsRoundingStorage.txt \
    e7e9f792cc73bf920f30ba3c89dfd443b5e6cec0cac7ff44217535a9dae46d8e prepare-expression-stack.py \
    5e708b9fc78aff87ba2a774f011d32516e8dc0eede8494b3354f7e13c39a45f9 prepare-expression.py \
    4d2aa7348ea4d585eedeb8cded44f972849403570fe276a871cb60c3ccab0608 extracted/LinearModel.lean \
    429aea03192a8386903c0fd79464f4d9b3d288a502a813611face5be25dc5d15 extracted/LinearArithmetic.lean \
    6eb60a648e7db420388f0480eef050ec4c35e43ed985eb6c6615bf31b141808a extracted/LinearDecimal.lean \
    8854513e3bc0de3bcdbac90c1f4ab18aea9ea17ba103e6b0c36da93c98216c32 ArithmeticInstructions.lean \
    ca256ff94d4ad3e267b7b3496539400c57e3eaf7ec2db8deb89e06e75ed59837 ArithmeticLowering.lean \
    78a37e05c2bba2fbf29fdf3a36ddaea1167f0f70e87b33c528cc2786e864d58d ArithmeticRun.lean \
    12ae537939128df2bf5334c4c6ebf2fc28e87f7f08e1cbd9b246805ccd423a60 ArithmeticAllocation.lean \
    e09f864417d0fa7d8e57c5e9b701106908ca530bb5e73a8ad0db0be49801aae8 ArithmeticCalculation.lean \
    ca71dd6ba24b6adb14ff3d185b36a00dedf94d0d3a47f6413e093f6c8dd6eeb7 ArithmeticLayout.lean \
    db2c50a24b5f641c64fdada93b511d9e0ce20e052e2216c5ab37a24066f271df ArithmeticLiteralPublic.lean \
    df173a009d647fb24c733389e495c9b1ebfb63b97a73e034de7e5f1d69986ed8 ArithmeticOperandRun.lean \
    adf1784215c3859692d7579f7ac2d18cc3308bc1c2ce4349ab56c3f5e81f6f1c ArithmeticPublic.lean \
    a6f22867b98841802a5df8948fa8ec3dc098a35135d9861eb347dcb627d5b200 ArithmeticPublication.lean \
    5e66b104ea54154d8cfa57860f318fe895870b1b0a518618cae0defb398c7967 ArithmeticRegisters.lean \
    29c06a922f92117f7723fff490a510a71dcdba193564cfee1ba944e62423e4c3 ArithmeticSchedule.lean \
    b966a7ecc463b118f5d114fa8a8ea637d51026218a07af4d1ca13994f6f33eb3 ArithmeticTreeRun.lean \
    81adaa5b9e1d1377ca2f86d17df9e287cfcf3d06a2e20b8b37595fdd130c9cec ArithmeticWitness.lean \
    419165beaf5e957a7d3dba5b4eceb22cb495aa12751c53710a188458894ced60 DecimalProgram.lean \
    c20d781847939de52ef90627cb94c6d17b0a5833866ad9d70df3100d757e85c1 DecimalContext.lean \
    0333618e16a5ca8492533bca347a7730a992a808d2b7f7a412259ac7c75c45bb DecimalCompilerLink.lean \
    6c2f5413bb883ce6beffafe538bacfafa574fa0e252a05e98b4f4b3e61cd5ce7 prepare-arithmetic-families.py \
    c0ffc3576f8d6dca7c84fcf992eedc56d44c478e23164078c858c27f21885f7e extracted/LinearExact.lean \
    b0ad7b145eac526f38af8ef97e51a02f025ca1c0473619106ec7fdb661132785 extracted/LinearScalar.lean \
    6ee7360a8630e51f2b121f39c3f3c22ef0132d9802f0f9e8fa85bd15e0a496be prepare-scalar-program.py \
    d2f0cfe0d3aae93b6bbe30211dea9d8590b7af8c99ecfcc0bc56219d9bee7fc7 ScalarCallBindings.lean \
    43a2a5571f68dc259572ed7fff9646a0b5eb04a349cbe3f224798090641e9acf extracted/ScalarBuiltinCalls.lean \
    d9f12caa4a7cbd42305996872b4906e8806632e46e35474e08ac94f2bfc865a7 ScalarCallPublic.lean \
    ccd6306349fdb4acfd4ac81a3b8bd2abd3c6868443435ef840f15b77e9e08a3a ScalarPairPublic.lean \
    c8fc608049bf8b78dc37875de4854c5aa843ca9ca0521b7d5327853413c0c414 LinearScalarEvaluation.lean \
    9c29da3cc78168c9a390bedf18ac271ef7f4333512a1322107f5614b1f075649 LinearProgramModulo.lean \
    09461e305094b4b704229bd53eb25e96a25ca9cc86f47e83935f26a828386186 LinearProgramSingle.lean \
    fef798cafd050447e6479f7148153f00aa228586df9e20af79a6d7d9779e9fce LinearProgramRound.lean \
    a33535a4fa29ba188e57cc59564b39fbcb4f4aa35fdb29be4adacf22f45ad1b8 LinearRootEvaluation.lean \
    8e075e7aa70be2b85b2d582c6bfd7ba1a6012b22c95779ccbadef18ec558c888 LinearExpLogEvaluation.lean \
    955ea4d2951526d5de6fc14809fbb0f3fa35a9705935fc8300c55f1334d83fd0 CProgramEntry.lean \
    d5397370bdee9b81d29d410e12b0286036b8cf4fb1c2aa25624c53b22a4eef79 LinearProgramTranscendental.lean \
    5e5f7ae2d585e1a821b4554fcf118cdb8692904fb7f9e5cdd81d84e58d7d8e06 PublicClassificationDigits.lean \
    bf52e77b0dd12f33108bd1798afaae6c558e8871bc92bd8309690913f9e75cb4 extracted/LinearCount.lean \
    5cd798651f5b171d07c381f675cf7ca3bf69b13f5f961cbc2086244a130c80c2 CountLowering.lean \
    7351e95851925d30bfcdd5ee2481e2fd79506d09bf9f4bfbf08b92fb593d0b5d CountInstructions.lean \
    c4ab800ae872b1b91432968b794f57b52f9465c20ea48ed6a97784621033dff3 CountRun.lean \
    a076f895053ce35695cc528f20d92e95208bfcb25003bc7229a943503a08934a LinearProgramCount.lean \
    7a14b69c461a3ad633946e4a3a765732fb1ac3ad28924e9ef96d3ba7db3bc79c prepare-count.py \
    aef3f2aaddc44acd254f80bab8a7d721d8fe703980b4f7f60f716fbe255638f6 extracted/LinearString.lean \
    fe2edf86d802719d5e174d2d136362da7b1ab41c22ce74ffa33de6f2e705ce4e CallInstructions.lean \
    60417e666829570521e565587930154db720bf9e0b7913ef41a2deb44a6e1d9f CallLiteralLowering.lean \
    7cf1bf0fa80e5696ac609f735731f42b920cfd065fdf9c292f398518fe6d7de3 CallExecution.lean \
    416912c86e3b9756ab2c8b70f6cc5e727b52d2134717f527d9c05e27ca7087cf CallRegisters.lean \
    863826b78be47f2a129a5af0e8b4943f15371e6cb97661fd319c8dfa5a4baf7b CallLowering.lean \
    2f6f6e97883f2e81bee22a82e54fee0b09dd45f1426640bad0ab87fdb28807fe BuiltinCallInstruction.lean \
    655d62ba9fc29d6a208ea089f0127f81fe56323dec21789ef283b63e3133c711 BuiltinCallRun.lean \
    c67561a2e07e1b9e0901befa8f1c0f11950c4da132087301975f7435faf34254 SingleNegateRun.lean \
    bd96db31437ac1af91ccc0d1864a824194c443c6ce3e233895ec793ce834b515 SinglePublicNull.lean \
    755e4c3f8efb4ff77615094067db448db822592e5524987b8771c63ef322cf6e ConversionCallInstruction.lean \
    52094e8a00e7ea0a8abda7bcdde64faec61314deb10114b7a2cc51e5754bab90 ConversionCallLowering.lean \
    137d576fb0f07eda916a2f3121f5e88e8758711c32a07e585310d07770b93eec ConversionCallRun.lean \
    ff9ef78c344edb5081f5e534fefef3fe3d6eefc6c5fc65707af0baec0dbfc685 extracted/LinearStringNamed.lean \
    505bb7dc22e0831d5100c9636349818381fcff3900269b9dde725fa38fac48ee ConversionCallNamedFacts.lean \
    22f8d1e698c4104ad26711d704ad371dbae9b82526448b2fbfd95618fdfb124f ConversionCallNamedInstruction.lean \
    f5947a65064a21dab1e64ad43f129fc57587c0587dd7452334443fc486a6ce37 ConversionCallStop.lean \
    d5e4bf12ce435441c3bbbec5b482b5ab16000e8f4525a94f9038869b1d9a4412 ProgramStringLinear.lean \
    bea904d656a436c82261a15de3e80a79f54106d74d97e50848fdce7b30dab313 prepare-string-program.py \
    053207236166241462ab4eef98b2b6df07d10903d97f6118044ebcdcb4932839 prepare-call-proofs.py \
    78401325f608748f94897bcb276c9ee9d976c94bd244506880aa4ccc725db5db prepare-call-boundaries.py \
    bf3987676b24b3a3fff6894e884772fac4349bfe320cbb203ce3c008f9080e7e extracted/LinearAggregate.lean \
    25d21866e41890ec001d52c090a6ee1bd52644e8093d7799baa26d9c9983f494 prepare-aggregate-proofs.py \
    2e640859da83eebecc8f41c969370f81ad545cf4b9cdf429816a08ede201bbd4 AggregateRun.lean \
    8ffb1b814f2308c925d5538693b5cd9ea3fc2cd9659c755a1b3f80a6bc8a46be AggregatePublic.lean \
    c83882c73f8be256984d9a7538b27db8cb0d4b2b3d4397c91b356a626e9a62f2 AggregateSum.lean \
    0eb5c56c041087c180adcc81b38856919c832dfdf5c411b9631ede58a9f7aa32 AggregateRank.lean \
    95f67c436d6e0847f604fe6a0ffcf4de365995eedd33b223a0ac060540c56a06 extracted/LinearInterval.lean \
    4668b7f6901e3f0db0fd7a37257adaa232cb65fd4f137f63a2b20c62c27994c1 extracted/LinearIndex.lean \
    d38592555bc58f924f94bd9123cee4850a977e8b88b6901485968f0e66afefd7 IntervalInstructions.lean \
    0c61d26e36e1a8a4be94d88a5e0bb49191891cb748093456aafdcf33eaf176a4 IntervalLowering.lean \
    4d1aec1bac1adc22287baa9fa1922e31af476ebd70405f051bc53f39818d3282 IntervalRun.lean \
    e57a9452ab7713e84103a2db745184ffdfc40a55561e456a80e4830355627627 IntervalCursor.lean \
    04b4ead278b18a9b7751d741e082c8bb6b2521397c94a10fd1bfc869e2dd3543 IntervalRowValue.lean \
    f777abd5bb173c473b1a204e98b38f0d49cc1f0833208bce1542b6e3db1fb943 regenerate-and-compare.sh \
    75b7ac42a2e820cbe6f966369bef85b99d50f5eae4da9a2c8a365f65721734b1 IntervalMachine.lean \
    f7129c8c28e474457a53d59dbbd0a15316940bdfdb187964a600a9914d974ad9 IntervalLiteralRun.lean \
    92e06477df1730b0c0ea01ae277990dd247542f985d6dd3db41817f0b894ac24 IntervalBuilder.lean \
    6bd1910c1f4393b65b9ff833c27963c2ae0d38961e48d75141bb6cf7d8e9bd28 IntervalEndpoints.lean \
    fffb42a72d5c38e0091a83c514b8cfeb63ec56e6784df0d6e6687b1dcadad6cf IntervalLinearDispatch.lean \
    fdb1565e13b6811b0396445cee868e1dff5332e1cfb240edfcdd9550f9faf8c5 IntervalLinearRows.lean \
    f7fe074441ba4e7d01510b9e94889336762fb7aa6621641a766def94c234c3ff IntervalLinearLoop.lean \
    380370dc7fba3f23762c558f5a91548983050b054e453ee1bf920b096e6bf5d5 IntervalLinearProgram.lean \
    7fae14b04312aa7d79ad20f1eec17fc42674ee12527a71aeab5d58842f31e8a8 prepare-interval.py \
    9388964ca4d299636306eed542ab71d82d1e68092f9f934f9f0cd50e57a0b301 IntervalList.lean \
    578e65855b7ca045e8ef9e2a60b6adb5b49a0ae24e90a7433583ab048dea8172 IndexInstructions.lean \
    d7890740de083f0415638d52ee849af8fe3122b60ed523024973123a07eab0cb IndexLiteralRun.lean \
    231e974f2a652441637e7c7fd507f45e55363352ef0d61d8256283b5532cfe4d IndexCollection.lean \
    4b1940c392916cd3da929825e5d58af45b3191d4b834ccf5200b6465129ee85c IndexRun.lean \
    83703e265512e1d88ccea99350db2c29b480369662c56e0697554a42bfde35be IndexLowering.lean \
    7d2122cc98029e1580edb33fe4af92d5e934b0446f3c5578ccbfc34785263925 IndexSelection.lean \
    4d3aa61edb33984d246f3b7bab81e0ce06f2206ab48b72affa0bd2c4b6825ead IndexPreparedRun.lean \
    edde4653f6cd72222b12b618c0878268ce3dbd7165b818cf41bbaa7f2e03d61c IndexPublic.lean \
    3637a353ea3563ed49115f0fbaa51ad5082ebfd36937b9f28024262bd9219ab5 prepare-index-public.py \
    67aea477607c60f83c1550857bbc84dbd8e50b0909d360533473b93fd605fc1f extracted/LinearOrdering.lean \
    e87b28d39149aaea3d7124ef04ed3349e35f3f82cc19e813e1af2c0a33289737 prepare-ordering.py \
    6a56fd74621446e4a8dfdf918e75e23135e618368bff9143f4926a853dd804a1 OrderingRegisters.lean \
    f8336e4efac2609a485ac0932be5ff53fe0f466121cab2bbbe725a6611579499 OrderingInstructions.lean \
    e694fe3679d1d98e2cc2f341387197e5416bd4e22176f528c262b6587d4b51c7 OrderingLoop.lean \
    afe8ed59275cb2762dceec6854aba813ab95270a421a705726e828b613e9f840 OrderingLowering.lean \
    e5d90d12f48d48507e0cc4c0069165532a263cf1797419209c9ea8e6c9669bf4 OrderingPrefix.lean \
    d7354745ba5370ae8ecedb7b842966f3006aacbf6e0c51b74590768e766a8747 extracted/ProgramEvaluation.lean \
    d73f1b1ee22402129916d7ee4025d85a2762c3e8f12eb3149a67133fada6d5f8 extracted/LinearCompileCalls.lean \
    54ef0a7d4e194cdf3ee10e2a06288136449219ff887274037325e39afeda8220 link-linear-program.py \
    03667d69d79c68a92be0e430961da2054a67e4686f0ff27edb60e86d03f2469f link-linear-model.py \
    a770f0efd98b97f745066716bd9fa9bc05f740ea5ef449119831639d33dc2c8e prepare-linear-llbc.py \
    156dc7554faad986f902dd4874814457ae2d21336c8afaf387b1e2d53f5f5ee0 ExactStack.lean \
    9974a0dd1aaa8220a9b313d28e3230b3c7a42b264fff1d604784f6128a38a370 ExactEntry.lean \
    e08de89e724e45b547e6c05eab1454582753b38fcc463bad37e22c84c6021e9a ExactDiagnostic.lean \
    103c11e8fc029293b2852c01d480258c966e4d53e8b7769f65faeaea86d096fa RangeDiagnostic.lean \
    a3a98eacaeb496bb8bcc8f9a5074d421a097c44c216f6061a1c3c893ede6ff15 ExactDelivery.lean \
    89c2d634660885019b8cc1063662928b353e721a6bd375c78267909020c405de ExactExpression.lean \
    3b3812ea1953a09cda40c1d370ce9001f2a5a383c6a6c84f118850139dc82f59 AxiomsExactExpression.txt \
    f7ab1dcc6ae8f9235d3da786fe49d249fe0e7669b7efcf5e345c9e2bf72333a5 prepare-program-llbc.py \
    9d213dd32ed7affcd38895782f0fe39df657da14a9371935e937de4bc1c23c51 prepare-program.py \
    36d3022122a4a8c38ddc54257d55942b3e687d9b03db026433fe2e94bbaef822 extracted/ProgramInputs.lean \
    eb26d5d2c9e485bfc9b4d678dc81444a7f1bd8c2fd52f43a7bf7e984271aa6e6 ProgramStart.lean \
    78f47d6e2a7de99a4294e862e2b7b483e2b9a26235a0eecdd8c1a658c7c0dec8 ProgramSource.lean \
    564140fdd210e83bb66be76efbd875a82568b8bb74340f6b1b246c4352547dce ProgramResults.lean \
    2ec1d0cc05e20d57629065d07e93d6ffb60f754431cc7a725aadab446ed90a00 ProgramDivision.lean \
    b08b52dab5b1e0bc174be38d3a8f9ceb524b88cd9e8e789252ae0731bc1172e2 DivisionEvaluation.lean \
    d3aad2c49cbbf3506725243bcab3275bab4f4e515509b164357292101c56a896 ProgramExact.lean \
    96dd0fe0c1df13fc0799ccd0737239cfa926f723ac158499cc0a2871bec24567 AxiomsProgramExact.txt \
    bfc54331dedd5fd2fb3aa3e9f4d7018ca6b7e33809988840fd23da730e1b8716 ProgramEvaluator.lean \
    821d1566c3d14801f46e8210e10b9df97012097dfb87f32d0a8b3fec01d66064 AxiomsProgramEvaluator.txt \
    32d3bb0632ea84aa373e34c405c79a8c97f9ce3be1228d5159eab64a6e38ccb7 prepare-power-program.py \
    48f7ea035b5ef6a23619a8f9ae98a459b3837a5dc4da36f801622cea0ce6f84b ProgramInvalid.lean \
    be3be5f9a12e7d7ea655864ca9e55a97902e39a6ba9ba58edb3f856cabe56c18 PowerComputation.lean \
    1ac3bc285a2ca0d60d25719c57040213693fd2abee070d07d819cc8abf00ffb9 ProgramPower.lean \
    141f33cca6853c5a3624b1e4ec49517e4994ae15c6584b2d1dfb125d7c1cd5c4 PowerEvaluation.lean \
    2c172de87c823b93ce0513473e976e426c2897783e65f30360357a3dc41094fb AxiomsPowerEvaluation.txt \
    1f8fc9e61df929ab08d428a72894a0dfd620e86bf0328092cc3362885c515666 AxiomsScalarEvaluation.txt \
    0b52307719bd49d5eb61921370b7dea16175ec223fd3c35e7fb3d31036fa96a0 DivisionDelivery.lean \
    4f30409968c8d37be28d0272c47d1152ec81f7ab4f422a9f6463356a72072a9e ExactNegation.lean \
    71b858d78b6dd9fc8ba6b93f05ace996a65cee6c710ba8071ed5bceb96d67dc8 ArithmeticExpected.lean \
    aa525f2df9e095a41cb6dca4bb31ab6e1bf2b8b3c87542763b2f58280c5bf217 ArithmeticSource.lean \
    02f5cab52465ce6de8196a30c7d49484d7800408034da58951458bab0218f565 AxiomsNestedArithmetic.txt \
    9d40cdc0e9bbf45302e8c59fb37c430ccbb9f1f168144ae57b8798297ac95662 ArithmeticLiteral.lean \
    b86b9ab5b4bef14e26f0dc73f385555ef192c024c76eff7e90aa4421633be311 extracted/LiteralCalls.lean \
    aa1693c88af089aac3113310b456abd63861ef19a853718605a3df601fa79586 LiteralPrefix.lean \
    2b41c9bcd28c14170a229d6153d2764013f13c413b7b69196dbbbd146e7300cf LiteralScan.lean \
    ce7f986d30a289c5ed4d8fb1a3464227d28f5a6dc870dffc805cd7ef5cdbf599 LiteralDigit.lean \
    cbed1d0b3134003467086ae3f80b7f973fe4de82de184c58a85694a61cbfa2a8 LiteralFinish.lean \
    137570925792de2bf754175afc931e53804a021972a63c6dff74b4af6b453580 LiteralSequence.lean \
    c13b3a7e979c720c963d8f26f493207110a0dbb640c5232cf68e9654beac9f30 LiteralDecision.lean \
    6b2af4ae5f022a26c0a26b1edecb83c0d75e5202f05187e4b27d8c9b2448e54a extracted/AtomCalls.lean \
    13f2eb30b9d1c413fcdddcbc56683faad530c516c3baa0c1b476c1e3bdc8a023 LiteralAtom.lean \
    7204165df62584aa93d8ea89f9bacc5bcb482ad1af8a10313ff764fb353eb074 LiteralSpelling.lean \
    17b4046678b584ceb57ef95d03cc7bec3c435fa5f0b3d3e4c09435a2966be225 LiteralSource.lean \
    5f48b6c1bf562a8352557a7bc5ce8cbf60990a821bda24a8d14e4cc7d586a271 prepare-literal-llbc.py \
    68ae1dc374efc18d021c81afef681cd2a00c00fed713a672f72ec2a2103349a3 prepare-literal.py \
    6b1a42a7b8fa957a9552c3c71899cc9953819bee48dd61308f24c915f1d21381 AxiomsArithmeticLiteral.txt \
    235c3f32801a093aa4c0abad9e329da0219c1fbcf615ca4832c4aa90e2c52f70 NumericDispatch.lean \
    b5e954576b96f08b2873687ff43f068287ae48aca73b639a130592a917766e91 OrderingNumbers.lean \
    23cf7b596a2dbcd3b78754ad875902b24635588a63945dd1c9fdad866403c7e7 OrderingResult.lean \
    bf519cdb7929e72af1f1ababe3474ec380fa8c549f0afaa35076a69a7088c571 OrderingChecks.lean \
    c05492bb9767d77c600970301d8066a9d022d6a1f678dc8c48282580c0d85742 AxiomsOrderingResult.txt \
    5843c2ae52c2caf5b77adb2afaf9363cb6dd3cb3a17d48931dc5c4f7e145d4b6 AxiomsOrderingAnswers.txt \
    7f885203893584c30dd0c0aaa5785a6503178d21b7972298600d843d3802d50d OrderingAnswers.lean \
    8b161358052fcc85d3408b1470c32a0829bc1d1ab303c64585403dc3fa61d0b0 OrderingContext.lean \
    6f3c00b8ce293f951194f51162c86e52895216a4d55214ef49d798faecf4b078 OrderingDelivery.lean \
    5f266edb12a44f3c06c2d263cd4bdcbc8a0da9e015172f58f93628c1afb2d547 OrderingKey.lean \
    d7db32ad811195f18f7869d47f16b5f73cd96e8e588250424eba56b31cb56d0e OrderingHost.lean \
    af35aacfd366ad0bca3a022b9700aa99097ee839934e7cd8e618287c1c74ddba OrderingInputs.lean \
    e49e510cbb833c33610623ed0e01af15451d4b3c522267db089c04daa7e4eed8 OrderingMaps.lean \
    be68e6c055ffb5dca743e0becf2626c4a1a5413b3ea32552bfe7458024eacd34 OrderingNames.lean \
    8a43385d21c90d9c5fea3a891a379fd70fbf1ae65d0c81cbb5ad3ac59d11add2 OrderingOutcomes.lean \
    cc0104529fce7d3ae3464721b33c546fb86fb3303d36568cdf85226f344f15df OrderingProgram.lean \
    1d1b123b58f0d538e7604087e165a34929946eb578153f59a27eb18d13689982 OrderingReads.lean \
    a630efdb013b12e09239bc1b264715ed47be67faeb9c049d1935ac3ce8c85ddc OrderingRun.lean \
    9fb79a5620d2f236edb7d0fe1b1f0c4a69d5b0e2a3e505fe8d2bb4fe9c05cb11 OrderingSteps.lean \
    7046c57c903a6f49cb6c552ffea573f9b81c67e3b9e2e1b8066941e44fdfab25 OrderingStored.lean \
    97e93b430dc38c2b5303aa0e14e25862e0d1f75da81e25112d89cb87d8d40c03 prepare_bindings.py \
    def77ddf21f6232597f000aef7384b64cf27ccfd63ad06b26de369da6a8cfead linear_evaluation.py \
    ae5752e2385cea31f914f74341cf0974ba3163c1d1d1fd5ecf942e91d0acb371 AxiomsDecimalOrder.txt \
    43b94a3ae814d1650c47c223a653bb5e777252dd37efb329b1b3a8dd641f8d6f check-operation-chains.py \
    7435101e935bf43c03f2178aab3d5d1c4084d1cfa768806a9bbb051b1f38edf0 test-operation-chains.py \
    64133b7a6ec77ea1204a7e40bfc553f3868a8b46815f135e742a8bafc0ef975d lean-checks.py \
    15e5ed3110b2719d03805746a4db4731a50d4c225c14f879e164721b65240dac operation-chains.tsv \
    a2be8366eeea59e29dd893f054a5a1193fe306ec549f9edb43e20a373a7b0ba4 open-library-premises.tsv \
    3b2b5340e6f94a4041c21192683fd8220d5edaaf471bf5b5db53116df5fcca1b operation-chain-status.tsv \
    3432f95b46d7f175a3e8df04334be589fd78bb2018f88c41849926ab24419e58 premise-witnesses.tsv \
    f6ae086cad1408e0e007ddfc7d321eb5916ef4965d336a652205a67093d4a1e9 trusted-library-contracts.tsv \
    195eb6af7f609e0a35b63272533fba5d88495900e6609c37772ae5cc7175d68c unchecked-call-site-links.tsv \
    e29bc72f2df730a66ed77aba7a9390c217993a0e2ac8acd333bfb225ded93264 unchecked-infrastructure.tsv \
    7462e0a7240a60cfa9699e13841c2de13ea136cb9610e0c47ea6f096d1e9cd36 unchecked-lean-edits.tsv \
    afaf9bece30455f31b14c71125b39fa54d2151d3199193f202e14db1d555e5f6 unchecked-llbc-edits.tsv \
    78f39b3ecb297266ff6eb0d9cc58f8d001307c733311f30ab0aceb750d48090c unchecked-other-crates.tsv \
    a232b4580da275a162ea3067f39c865d54fe92a1e0046ea30259369774863808 unchecked-paths.tsv \
    50f031746db08538d0befa509dc6e449931b62faa045360a815d23153a689a48 unchecked-product-models.tsv \
    9f139280b60d69f484e67fd13a3ca933e120de9f7f3707aa9e651d2dd8aae366 unchecked-product-premises.tsv \
    7286ac5d2696a96d796202c77481c7cb979a73032e6e0a7dbb17988203442794 unchecked-rust-evidence.tsv \
    cefd9a84f6c7dd36bd5b724759193d9024e6457e93050df78a12a663ccaab4cf unchecked-standard-library-models.tsv \
    42cf931d1c428ba64f407eabdb13747397e5369792453f29eaca4565378c4842 check-trusted-paths.py \
    65fc39ead9f23b01707234e03a6c7da7ff6b024237949112a76a63dc11587220 trusted-library-paths.tsv \
    707443958c2a18f6f51c23f7bf58369a379ea0c3a8318ea4c376c8ef70f5c9fb StatementConstants.lean \
    5a5021e29a2d9645127a0561d63fb85f0697c0be59d1ae2679aa12f7528b507c extracted/WidthCalls.lean \
    4718711f0337d7d977717074b9bed5958b4ba86b0b8ddb1b9c20a4dda5b19a80 WidthIterator.lean \
    ebeb3594dcf9de2a42409c670004ebcabfaf3a503ad119c19554c682bee224e0 WidthSpelling.lean \
    c100d81c92fa7a47d05cdea966963a0eb716edb61e3779a8fe135e99e8e3929e WidthMatch.lean \
    3eae0b646107c5d22f04e436c8a72096abc048bd0fc30124d47194bcf42ffb84 WidthMaximum.lean \
    5387e23c78c90070c0e03dd4be256b5599e22b6d6e75b30c491500f061dddb3f WidthSource.lean \
    0ceafb9408202b2b5ea2f8ef377e5ed652a0c5de8219ee95d5da15e9d797183b CursorRead.lean \
    595e4897b957d85a2b26f7d43af2890d000851331f57811113b43372207d373f CursorAdvance.lean \
    7c610cf7b80281333430170b3cdcdf0753911b55355aaf808318cc4636f7aae0 CursorNumber.lean \
    27264249bc9c5e2222229099c3a301b634244d58a0a6900955b169e863f6c072 extracted/LexerCalls.lean \
    f6cef4ec6fc46ec2acea52d6b06b4cec6c22f6e80d764d2096581a672ec5d440 LexerInput.lean \
    16cc5aca540dfd5d46bf3c40ead9936b1be471932e382d7d0070a4d6cd844eda LexerNames.lean \
    5e519cf221a24d8b559ce763d0cdfe9459a5e64767d592ab991b9560bfbdddc8 LexerStep.lean \
    2f2a00608a918d4f76e20446cf926fe3d3379ea3e9157b963d02ac068f6107b0 LexerNumber.lean \
    8a3895b98cc1666b5c6502597f249b7dd1c6762d70567b38dd9398c8e09d511f LexerLiteral.lean \
    b4fdc51614fe71c1b9332a45ae756a06eaf3fcb03383c1f951959d9fc1382303 ExponentDigits.lean \
    0614148bc3a966fe1528b2201f9a1acc934868995c76046f787132ad6488654a ExponentWidth.lean \
    54a0e87f7bc393ebf5fe3b2d2aaa838d67200d5b6230a9ff2aae08072e5052b7 ExponentName.lean \
    64b1aedff314dec77c9d7e1198dd8c2bb8f8a513dca52fd296eb775785f76616 ExponentSpelling.lean \
    9572823547b22e463e6e7c03f1c8242e1319ac6cd557f78b905f31f9e43cbffa ExponentStep.lean \
    59a22838e7c27976f978a100cb37581e1a68f86b9b6cebf7160e61434073522a ExponentSource.lean \
    3cb2c498a12df4dee68ac7b33abf897e4e8a96ef78db2e9ede4cd9c992e19ddd NumericToken.lean \
    b3ec00ae2f085110205ca4382790039b97a6a79498142eb2a801fa0a83303eca AxiomsNumericToken.txt \
    51232446fca63fa0f588c9b7f4e7432da7f7bc172548876bea52d7b70d1132be AxiomsJsonNested.txt \
    9134d54a5f747318945be5b23c759ed309f7c8d80a25a570ca8db57471c94ce5 JsonEscape.lean \
    e523e276932a892a78d0ebdb5da9ae6023acaced23afb37848524d83bdbf5900 JsonUnicode.lean \
    119769eb856afc00db7b8bcda143ecaa0011ea369a6795805053915e79c6b07d JsonLeaves.lean \
    1908eea6ab7bac35ba55e56e96fea031ae3d178b8f9b3388cfd1956a3682ec95 JsonRows.lean \
    32734d9443dfd9f135ab6a9906a0ae54adf59efebdb1946e488feb45f1ce805e JsonFields.lean \
    7502e0b75c4802a51ed6322fad2e9523811aab28f92c31914ff3973481ffd74f JsonContainers.lean \
    29d0b97f13d709fd41e54cbd165164f04f0a7e7d7bd6af3d897e9f1d8290ce0f JsonTree.lean \
    2262eb087de75540e690df03091d7aead5ba9921ed552c58cd7540f1f81b7f40 JsonNested.lean \
    eee01df267bfb9585a3e7c00c22274d6501e507b13bf0d0369d8f20dd0e50b4c AxiomsJsonPublic.txt \
    0d9c1a94415b4c138c8cc7c2c1bef0d24395dd8061f8e7765a4c364021738db6 extracted/JsonCalls.lean \
    eec99dab6a61dc699b476f02121a03e164cb8d99698f97892a6dbb871b62a4a4 JsonNumbers.lean \
    0f358b839691c962acdb6fb9e51bfdb76f6cd8fc92912f65704aec42125562d9 JsonPublic.lean \
    c6b276f71fdfa0eebd64e959f243594c2985ec425bed77f4404c1a3e1ab083a4 JsonWriter.lean \
    b6c6a423ff649bbf305b92c1f191f81b594662dc1b6b58bce245be3c5e70ab8e link-json.py \
    fed62ff96773dd133d1b1b3980f780f393ba2dc88ad2a6bfa43fb1b158cb0357 prepare-json-llbc.py \
    c8f22697cb5fb98d94395bf89f6094cfb7029b9717a9982b3e130904218ba2b4 AxiomsRenderDispatch.txt \
    a61ce7f3babb2d12d85601519a8f321bfa56682d445e950ad848a1be91fefe56 RenderDispatch.lean \
    95e3771f3ccd5ce19ae79e3c97bec565dff3be7a54eeb474d742ada5505304f2 AxiomsRenderCharge.txt \
    5e15ad8faa65faea4d58c6b0d465f3d87a9342bb17fd40823bab1ec6f5b3069f RenderFrames.lean \
    4c00207ae90196fa198c52ddf5a221a4110aa5b8660d554b1808b08d95448c8e RenderContainers.lean \
    27bd2208404aae9c0bcb9fa5194cec41a5bde094d45ad2f89f83c410e536f466 RenderSpelling.lean \
    5230ea63ee4ad53d30dc8a1b90b51a757cd496aa3fb8e348092633c8f9a81f0d RenderNested.lean \
    e5fdf5288e2864eba5cbbd2312a67585d637f36a7e9ba455761b852f5e1015fb RenderCharge.lean \
    a6ad16268551672020440827629abb54922eeebd9ec0131e92e78332c685b2ec AxiomsRenderValue.txt \
    7b62721ad7a7109b23754dad9b6d1e4c3882ef53efe3cc31c12c420c327ac16f extracted/RenderCalls.lean \
    96528f997abe7990d4ff99e2c7a7178873e07118b47398fbb5a932945d0d42e7 RenderText.lean \
    019951f834865a955dab85d2b3d1c023e9c02cb2eaf374cbd097176647f8ec08 RenderValue.lean \
    f359bb2c00f38ed8879086cccf52a3fd7d1a2642e077fab18398c8ccca535171 link-string.py \
    a7fd7d06d355cc406b2aae3dfc0ab1ea7f1f70d4d1ad940e297e9738f7ba9226 AxiomsIntegerValues.txt \
    f2fa0fac1877ea335e95cd2bdbec5bbc0a3a7afe25cdfb3ef206dd77742d376f extracted/IntegerValueCalls.lean \
    482b3bba4e33da2671ad07b0f2e5717ca871155ea8fb56e1768a6ffb54f7f0ca IntegerValues.lean \
    23ee5f4ac30f8732b8a03a95865f46fde97c1841ef3a082f00f544f8d6cc54d9 link-integer-values.py \
    3bc1ec24f42c82189829b08cc65a2a013125adc54b433be8c6a06e870d781182 AxiomsDecimalEvaluation.txt \
    b6ef5d44ac4db8ddf51ca45fe75360e73e187c43b2a417e713d6e6d8e7ce1822 DecimalEvaluation.lean \
    8dbfee0a94fce8ea01ffbabb3b26eba847b257ce7461c9abebd6b4fbd9386f59 AxiomsDecimalCompile.txt \
    63358bdf7b8fa364ee6f6a85e1ec85c2348ad392626dc63920476b81a3e1364b DecimalCompile.lean \
    003d8ae7c664043915f87a3c56df648512ee3fc32f7f284ff49b30825b27e81d DecimalLine.lean \
    12ecb5a20939b2a8ce4b19a6a4d4a0250455f25e6cb0273c481cdf7ff877a500 DecimalParse.lean \
    af57e5424166ff2f5efa641d5653145806b0095b09cd42c650a96a23f29a2402 AxiomsDeclaredComparison.txt \
    69d87dfaa04dee2f99b92e9cfbecf66e68ebe4da242c56fed9a42555a0b124fa ComparedSource.lean \
    65a52ea0974aee4fda6713ef348b3948d02fc823215508663c87c9726c8391a6 ComparisonBindings.lean \
    fbb4332b06dce879ddd000f1f8f8267cc752e3174a6e8798db419c5e68039d7c ComparisonFrames.lean \
    74d11a635d3d2f25b0de5f3f80d8d1b5792ebb20b529f5f7741e4cb6cd51cc85 ComparisonInput.lean \
    aafa8deeff63632da56526a9f2886db604a187babb8e135d8a8c465d1cdbdc6a ComparisonLine.lean \
    a5ddea7216320a9f57880f6766a6c8bcad1f3bf6f32f10f23fdaf597dec1e61e ComparisonOperator.lean \
    7cc4d17c6d5e73aab821f89bf8f8ccd373041a3ae7fd733e9d8eb4b639672f61 ComparisonPair.lean \
    b41a2def899368ebd408fc228aa3c8e8ef27956f6cee8a4b8ebed7c1ec1ba926 ComparisonPairs.lean \
    e88b4838081664116bc3e63b61e681a6e81f8e41b52fa0527d0d8a28e17dd582 ComparisonPosition.lean \
    86db02f2c8e4d65db9cae7be21454bc1295641d10e20a611b0f8d6a83c75d13b ComparisonTail.lean \
    5a62ac972d5b9a45d0ed6bd6b846cb127af400f60cfad08ad556c61aebfa56da ComparisonWord.lean \
    27314ce8829b9688e461c30e72c48b08f65e220a3733d8393b60710cf0a460cd CompileDeclared.lean \
    061067f48a6c10d2c1ecd939c230db7c46109ecbbc2ef73801ce0c1d42e12373 DeclaredProgram.lean \
    1592675772c2bba667c05e10a860a31e1d3d0282074f1ae962f18d1f5d691b66 CursorLookup.lean \
    90d33a022f6d335f1d515f378a206e7784e90237a4d35566f3e6e23a175d0247 DeclaredComparison.lean \
    f87a53d5781cfecacc87e218e8afaf3217a1df932b1ebe47400f24792ed465c9 DeclaredHead.lean \
    d8fcbc3223e1f845a716917db50e8383462ba67a5d7494e1d7dd8e66fa0e0279 DeclaredName.lean \
    4b4e3205aa6eb004bc32c85960ac4033cf1ee67996f81fbe1a78495f2b062864 DeclarationCapacity.lean \
    c4a3476e3dc530993b188e78a47599fbecf6dec844da25e61e61baa6aadfbeb1 AxiomsDeclarationCapacity.txt \
    7ed57b9fa0dfc1186f63f9a438b3d6581d8e82352190dfc2a1afcd1eb7239584 InputUpdate.lean \
    1bf2cbe55edc3de951b365eed1e5c8bdece18d99477999c675aaf4f6153b744c AxiomsInputUpdate.txt \
    2b9b02cf09dc002342b2ec84c00fc5114d355bc6ca120ebc92158b8c0ebfbb56 extracted/FindProbe.lean \
    5c419b39207ad06dd2649019212e87ea2e41d68bb1bc5e16a3cc8664b97a6e3e FindProof.lean \
    2511c8fe4f4162c92e40f6cef749f01039742bb75bca3e075204e7d1db19bbb6 IdentifierPrefix.lean \
    526d7c87fd5b0c3584834e057ec20249e1a5218e577545eeb57d54db81675845 IdentifierProduct.lean \
    359dc79800b304dd74702ac5291650a4337b8fa08277f5363ba0073bd21169bc IdentifierStart.lean \
    5da80729752b80b9ffa3d4bd97ae5b4c9555fff993d3dff8979a472e0a367301 InputLookupIndex.lean \
    4a01b0243de3c876459e61144c257a8b155792c34b7100bde67baa75a7a9bf7a LexerStart.lean \
    f8fcfb71a028842f5d8893e814437da2a8a959b6d3be9cb6726eab483480e40c extracted/ParserCalls.lean \
    69e775deb87dac6fbc505f2554c3f6d1958c389fa00a89fe579f731cd95c25c2 extracted/PlainCalls.lean \
    b0a2cb26568a07ec16f895ead077beb3424add2ac73672cb2688fc0f9f187109 extracted/ReferenceCalls.lean \
    7289742c45243590295870d600f25176468170b23ce492a053e40ad599a9acab TokenTrace.lean \
    640ce5218c70acaff297567853c04a41795c0ceee6a5d7dec95cba23170cae3d UnicodeSource.lean \
    ec269393336739b26f4b64282d045f71ca90c5ae0e72f2220528b664ebf31169 prepare-parser-llbc.py \
    d4f1bb2b949e2339e06469bcc3292dd30c70d0ff097949bd5fd1d9d4776852ac syntax_llbc.py \
    1dd7e628722e8d8eb79723f152f77e851502219c56823a296a2b9e07a4fdd245 extracted/FailureConversions.lean \
    c550a46674722548add6abdd933e5bfdd242fc8275b3696e746f8f4f0655bf0e prepare-failure-conversions.py \
    ab6590778e5a4fed03f0106191a92b2ad668355a90318e25a8c605cf21bac535 link-failure-conversions.py \
    2de7d231db6e86fe936f26e25704e9b4207b4cfcfbbc3147f87b7e7e3bb4b242 link-budget-inputs.py \
    9a16e6beb1ef52f87f99d58f5e8f0cb8bc50b34f3f050aac89d4a82bb37efc34 link-limb-digits.py \
    0f7954ff46da052f8613579e2ede12100f2570dc042d1201155a09081deb138a link-identifier.py \
    c0bb3aea14d2a0b90c937c300a9eaa3377df63ebc7f9a91c77d464dcb0bdd2c2 link-transcendental-calls.py \
    e2685cd6301dc842df80322bcdb7c344dde8f186b9accce1ecff6da888ac4121 link-variance-prepare.py \
    ef1adc582b961176f759024796aebf99cc2746eb523e8e960abbffe67735cd5c link-operand-calls.py \
    3fc7cc0403e77567bba6664bf7f13f7614716690d87a2856e3b934314c9f925a operand_guards.py \
    43f0ea189f136eb11be7c2f6067f7a7fe558d9cb7dcdf71ddbc8cb3b277c3a00 link-median-region.py \
    4ae9eac6f137cc72802a0415a86310c96daa4626dc41611f52da54a987dd3adf link-median-comparator.py \
    1e29b61f4ef6efd490a33a66022f01e993d335fa1a7b0274f8fa14441b8b3356 link-root-callers.py \
    bc2ad034b98d6d4de0c09b125936b2ac2aeeccc70b874d794a05cd5999268707 link-word-division-digit.py \
    37b5a75b3cd5e8c070dba298253261127d250bfaf971e5ebc27825471b0429bc prepare-linked-power.py \
    8d1122a4d2abb5c4f8f2a70df88462429d9ddf18d394122b0df862fb00b0fdb7 prepare-root-classification.py \
    c14a1703f01e5d37fa0a003098dacbd8432f2bff9bff5ab29e0fe3248283f230 prepare-extracted-word-proofs.py \
    6b893c811567ce2e53f156e9b5a6c7529fe9ffa2cf37f0646f4546e731d75d89 prepare-division-comparison.py \
    ef4bc423757a379b1b68d4c9e8c05d3d08dae724f4a385721721185e012cd01e ExactCombineModular.lean \
    99bb44eae0fc0e2680323575845e593713a25676d918158c43041ec41303aa68 DivisionExtractedWordProof.lean \
    8ab90d243282de231efe73d511487b8265117e9626d54c62a01954c9d3b3c012 DivisionPremiseWitness.lean.in \
    d5d092da9822e167c043705544e0d9970d228d1ec252b2f05df50c2d381cd809 prepare-division-premise-witness.py \
    a76db3b9c8f42213d9f4ae83794d690961c193e961b0301d692271c264b61945 AxiomsDivisionPremiseWitness.txt \
    872baf8205bb4b5925e10524f61deae3c6b5ed87d7296e0804c86f11e8a6baad ModuloExtractedWordProof.lean \
    c502a1fb072c8fa2d24a59c89782642b7a4b9661fc83eac937e5fbedf46f1192 AxiomsModuloRemainingPremiseWitness.txt \
    9a4058310b520c434ecf3cb132a4f4687cd257bd4c0aa32069b6384bee21dd92 ModuloRemainingPremiseWitness.lean \
    51b3958489544fe0bf1bfbb49d72314471adecdaedcd8787d2b5f3b9f20ab7db IntegerProjectionStandardDischarged.lean \
    0986ca2db7129228ce07d5815c68c2038826f8ab41ec299e903fc639716e91bb AxiomsIntegerProjectionStandardDischarged.txt \
    24a61cd6810119d6dbf41780a41a8924ef2d81c8cc77ecc65ee35fe675f8b2f7 AxiomsDivisionExtractedWordProof.txt \
    051ef58184853315b4327c04f56afe65d5ed23bff129bc390e969b7eb6ecfac3 AxiomsModuloExtractedWordProof.txt \
    405f0ad738472544335e439b19a8d739ea7a0b4b5e2453cbeb7476e29443930e extracted/ExactProductCallees.lean \
    6d3c21f474f169daf168f9c289479f1d82dd8ba8e0ab23f0822cdf4c3f736c28 SampleRatioScalingSpec.lean \
    aca992d11be8eef4c770d1e3fae126e941e7ceaf68d3a2b33312a5f1c4e967a9 StoredResultSpec.lean \
    bcef68ff996ac79b9a1650a3f8a433a2a310c96b85155fab7bd7259f6622cbfe MeanAccumulatorTrim.lean \
    0954c4cb738122a0e62295eb30962560b48f8977154f829cbfc98d4ae8f21d61 ExactProductControl.lean \
    072e6efb8f774a7b9ee7537cd138ea9b7050a69efb07c53a1f462be3b15c8df4 NormalizeFromLeaves.lean \
    b98803b4a6dfe79aff22f63f4114b9e4b776ac034fccc2f7dcf61441050cf285 SampleRatioScaling.lean \
    90156c31e6deb49ed1666361e4646bb267c94e31ad6b75e01b1c61ae21654006 SampleRatioSpec.lean \
    21972140a9875ad79f543d4c87b71ee58176e28c3c679f89617e8d0cb5b0f21c MeanKernelSpec.lean \
    5503d62e3df6340b2ff3c695251ce34fc4a250f23210fb7e2f3af6d94a0ec81e ExactProductSpec.lean \
    aab4c043f69abb5ead8a7c77bcb15d87ae4cb32b83e1e219e5d63a181dfef526 SampleRatioDigits.lean \
    f26b98eff945ee15e831975e3f185e09c01235309966e54fdbe95f0aeab75f31 MeanKernelModel.lean \
    5b704b30402643763b48c42e56ed5ac8b47f215233e3e3a3921218299cc82199 MeanKernelProof.lean \
    ac8a774b0a3b33c5d4cd6c6c275a52b76c407cef535e0985b9f02fc610471e2c ExactProductWords.lean \
    5f9e6a47bfc527962c7777978fb45363284c38de2f8c456a2e039c9a1b3bea0b ExactProductProof.lean \
    1e6f1ac494586c540c71d7b598ae454bb8978ae8b928efa6591b6524d66707fe SampleRatioScaledPrepare.lean \
    126ad063a80f83d3bb8dee41cef81cf795c82990ab17087a08bc8738385f2953 SampleRatioCompose.lean \
    bd9a4db72b5efff1f9dcd0383d0aed893292eda8532e062c1e8fe40f544e64f8 SampleRatioScaledTail.lean \
    fcf694078aa46e6d9e1dd22b2bc43377a5b60ef3cf5208cd7023ee1cff732e77 SampleRatioScaled.lean \
    8ce870dda7c45ca0313bf2126afcaf701c6690eb1f1176e1dd69d4c61311b729 SampleRatioProof.lean \
    67d235bfba0622a3d34c3af90ef3c6f995902ebec2963a5a410802d5c2c4b56e DecimalSqrtProof.lean \
    9113df618898230aaabb864702d4b30d9ad6936e590e5d80b0bd5fb5d8988e89 DecimalRootGrid.lean \
    a8643ab8d0b1499397dbf3404cdd093898ccd5245b77798351b05faf596f47a7 StoredRoot.lean \
    42c16d79738591a3c39c2169541058d106e3dc637bf3c07155917e0d0880d25d RootTick.lean \
    84f4cafe304250d79e1cfac4c55b2ff41d6cda766069ce0de6269281d91a99c3 AxiomsRootTick.txt \
    548d12e8c08496612227df1c73bcb51a1aac14af35c0c3e58aaa7edd48676be9 AxiomsStoredRoot.txt \
    1557713772bd71b81a2904b77f23f57c77b8d22abb167aa5198d2a60269adc9e SampleRatioCombine.lean \
    6de6196afaad5f670f841c807d28db1f6e665f7b123a80b8bb3a8de4646fb67b SampleRatioLeaves.lean \
    6d585c75b89fe8805f3e5cc3d4e3b046800bf439c41ddaab9f236431e898249f link-product-callees.py \
    0c85ce40490b06915990cf32b3b96f9f7556475f31d2e763d69e587c6de0cfbc SampleRatioIntegrationAxioms.lean \
    6ecc8cda5d14610bfa821b58ebaf4a4e7d8b918782f0cb2ef56d793eed1e238c check-composition-export.py \
    84f0aefbe275ff7ba88b3e5fcca4be190ba54ff7c7afd0c476a3fae00b7fe3dc composition/AddTo.json \
    ddf7dcb2ac973b1194b7aba3a705334f11b97c1d1218787e7fa8e84fb1859c73 composition/AddToSign.json \
    1f8187c8b0160e3ac9a765c2a1edc862d3ad27c63c7b39d5d0dc81f375b816ca composition/AddToWords.json \
    fe68345093a96ef54774da6b82afbe3eadcfe476f33a4c830ae150c44736b254 composition/AggregateCalls.json \
    ead5aee6a7cf7038b420ff4598ce54a6cd8053d9f2bc41ba4f5b1c0b4b5f4794 composition/AggregateDivision.json \
    c0051dad2bfda13668daaaba028c3e45fd6618a100cb8b9ca7a4e6038f2bde77 composition/AggregateOutcomes.json \
    a583d50bb83fdaa9ee962862db67d8015d5821007b2389a43c79c476b7f5bc4d composition/AggregatePrecision.json \
    084f339334daf6f5047f9025c595eea5422bcd4d80fd1f3a193a5d9e24d12aef composition/AggregateTerms.json \
    a1cff2397aa114669a4268727915cb2ea6dd939a3de04186d35fb908aaab490b composition/ArithmeticClassification.json \
    f1eb75a81e7d7d3c101f1eef63dc9de77550b480acb7eea4e98f2b55b43a5c2b composition/ArithmeticCombine.json \
    7edc1d9d417c8abefa3817e9904b19d44dd9eda5895d4934c6b9588d70219d86 composition/ArithmeticDivision.json \
    7eee44912fd42c963f5f1c0e2c1c20f8fae4e2636c952a32797e3c3e1f529f37 composition/ArithmeticExchange.json \
    62e7f80fb87a4e2fe6a4bd955749c8da09f647a726dcd21756167941a393cbd6 composition/ArithmeticLiteral.json \
    b308c967c5251fb200585393a1b9502942ae36cb58458366c550f262b5a38b86 composition/ArithmeticMultiply.json \
    cc559c08727eb341d6ccd902c07655ee44cdcf31328686b2f9fe9d1f4a1b44a9 composition/ArithmeticMultiplyValue.json \
    7d8250b49d194810ec2c2001c264fd6103e280c70af6a2acb172ba797655f2e9 composition/ArithmeticPrecision.json \
    89335a2292c79d606fb95cf3c036cfae68eb4b058e9fd4742deeabb2922b0dd9 composition/ArithmeticProduct.json \
    e02124471806d5e50d0e1fb457f823e5ac881c4b208252537eaa6ab1d6e156f8 composition/BandFolding.json \
    f94148e6e9aa5448b7d295c3f09808146aa798e954a7fbe8e83f644163fff46a composition/BandMerge.json \
    3fe8747ac7b46794e3199f8dc85ce0be6127e295abc233bbc796dce5342b6b62 composition/BinaryNumbers.json \
    f448c95d4707a926b70f451170c38977c95234b73807dc322e52d88630105111 composition/BinaryText.json \
    114f7c22738956b9d91dd354da8d5c16803e8f495cbf7ad9065d72796b8cacfd composition/BlockWriter.json \
    bababf03a13cb8a7d7ae6804543c7ba163952ddf610886c9a3ae4c214dcbc21d composition/BoundaryDigits.json \
    75aa4da69b05f77586cfa057fc03b8bb36ced6f9f1082f281c09262abfdb7ab0 composition/CoefficientBlockWidth.json \
    7dab48aa558f0f5bcc3849cf7a2c3a5631e7d2e4372a179ab71d24cfa1f5e4ff composition/CoefficientWriterAgreement.json \
    061b33f60463c8c4b26b812c27d7f047658972e4f3803d93ee665b4b0d4280a1 composition/ContextEquality.json \
    45a32655ce80877f30961157d09dd0b74870dc31794a3eba47458ed9ceaac73f composition/CoreDivision.json \
    14751668e79caddae81b910f43b14d0978096d125f121064d0be8dc8ed71181a composition/CoreWriter.json \
    809974dced01e8b2611badfe4564a979089e46aa68abb83e1c085902141b72fc composition/DecimalArithmetic.json \
    ca9f63b3f4dca3d1060c9fcdaef916bcaedae4afcb804784871abc9041be7eba composition/DecimalClassificationProved.json \
    95f5a9f512c087b1f148f2e5c43a7c674e796ee02449fd01871b7fa1c7136add composition/DecimalCompile.json \
    65ed3b1a39428c1006ff84d10352cca8946be2583fdeb9d981318a7000d037e5 composition/DecimalConversion.json \
    181cbf53189d1ba041b083185bca4524e683e16d03214c9b74c8e3a37e5a318e composition/DecimalDigitCount.json \
    8061887b490ec75aec7525d96586641cad72f6690cec812ee153168a549876d5 composition/DecimalDivision.json \
    9063447c44c68791b18ab9d4b48f22f16152cf01cd53d7edabbd685063bdf362 composition/DecimalEvaluation.json \
    6cf6370c07e31a34100f52598d8d3be6fe03ad9f38948f2ceaf122d7aaf9fc9c composition/DecimalMean.json \
    e39e79425143e4a83f22d83706d4ae85c49b7a3821fe6f557eff6726993dc641 composition/DecimalPowerTable.json \
    db884296c776ca6bfedece9dd160477c6383fa07554459f20eabb7caf7914145 composition/DecimalQuantize.json \
    06516541e35d57e83e711ad3a2f37b16ff72b72b4c3408ae8e995aa0e5574414 composition/DecimalRootCaller.json \
    f7fcc2f8c6eee62d93a8cf93088d161011f17c48489a6d960da652b145eca0eb composition/DecimalStoredNumber.json \
    1d93f0b78aa2deec3db5b6e08d6e0db33af197c8e392d240c599fb6d76c7e736 composition/DecimalTrailingZeros.json \
    1353d7b8c85f7195196c5eb07212d9d5a12111d8b9701cfafbb37edc67fe1cc2 composition/DeclarationCapacity.json \
    37056238fa623f497212ad39fcac9edbfb42d27f82e90e257ac1ec6d1fb76698 composition/DeclaredComparison.json \
    bca3fdb74da8ab5d9b7f70e146843bb4bbf0b80a6a6774b30a7909a18d96a1f6 composition/DeviationPrecision.json \
    895944cecf53373536fc4ad17c708cc2294a0d0aea73f5ee0fc5110cbb7a5ade composition/DigitStorage.json \
    8528d197767f7be6e5fea7c6f552b3e1ce5ef7f884f7a46cd7123f6894541ffc composition/DistinctRepresentatives.json \
    f6ae54fc26d1cd07258f945719ee46bd55ea588f9b718833c8178f0de6fe7dd4 composition/DistinctScalars.json \
    f1eb75a81e7d7d3c101f1eef63dc9de77550b480acb7eea4e98f2b55b43a5c2b composition/DivisionCombine.json \
    bc968f7984cab1f2fa11f593651fc9d0d8b439490c47e7ba8904890b63baaebe composition/DivisionExchange.json \
    d47931452e03b638f23e8c55af13c6b9b1bd7ad5c21a8bb79c28c44ef0dd9316 composition/ModuloExchange.json \
    b308c967c5251fb200585393a1b9502942ae36cb58458366c550f262b5a38b86 composition/DivisionMultiply.json \
    cc559c08727eb341d6ccd902c07655ee44cdcf31328686b2f9fe9d1f4a1b44a9 composition/DivisionMultiplyValue.json \
    a2ca85f14cca9b32744bdf7d9c84866e12160b07741213c59a89f4b28c89b671 composition/DivisionPrecision.json \
    553b324669642f37a7486abfd71774d34d7d10fbfe6119e4e190587a1d135fa3 composition/DivisionPremiseWitness.json \
    71572a2e01c64170619f0f741a36bf1e06029a0af50a748da008332b60e61f36 composition/DivisionResults.json \
    71f6c0aaf949f15934b493d80543176d62b849c4db5eece6a3f5487ce835a200 composition/DivisionStorage.json \
    a0b4060177bfe92c3c4825cfab8aeece355b7ffea67cb1c8e6f48a0dd8df7b1e composition/DivisionWords.json \
    57fb424942cfed9b5b7ceeaa0364f965a436a116c0dff0cf4be2010c698a096d composition/DivisionZipAgreement.json \
    e3a2a3b41f12fda93e0ffa2751b12073bcb87c71d321d275a5ea2afa795f4c9e composition/EqualityBoundary.json \
    8d458d33847c78a7687c1db82d820dcbad61a4870eac013bb2cd79334fffaba7 composition/EqualityDispatch.json \
    ea5f216f9ff865670244fef5fca2a88f7b351706509367e33596b427ff99112e composition/ExactBoundary.json \
    8dba016ef7c9d1b0d29cbe787ccef424a1c9754109f44036c567b8f4a5f110ce composition/ExactExpression.json \
    93cb3f178c91b128a4cf9a68bc470acee60c158dc5125baa1ed12514eb468cb9 composition/ExactOperators.json \
    ab18114a04ec530895e57348c0a333945ded7445213b9b2ea619f13004f6e458 composition/ExactSum.json \
    3165ab3044b3d394d88496a1c78f8d1949d796fb4b1d80f3179c5b9f16e86eab composition/ExpLogBoundary.json \
    775cde608606e8fea26f6cb6128be19ade4cc83a1ecce9af21a42c7c2eb3c2fe composition/ExpLogDispatch.json \
    d6cf17528469095fa19579657fb909ef583703730bd706f27785adf6c87177ec composition/ExpLogEvaluation.json \
    d5c628d18f82b35a87200576ad740c47d9535348a45d421cacf565f03594b416 composition/ExpLogKernelCalls.json \
    a134e0fae5a35a07ebbfa24199fb85f6e69cbb32f90e6a0986ef5810ce29e449 composition/ExpLogShared.json \
    6de9a30b04768240eeba1685e52d4784c32b5cf7ef83b57bfd9e37f0222d3ed9 composition/ExpandedOutput.json \
    a7e2bafa5236f213d48588b523d4cc311d16b0f0cf6b2702fd987982b199626a composition/ExpandedSum.json \
    03513bcf5d59b13891a8c3f852ae487e99c0a5ca64f539f9a1a8216112b808a0 composition/ExtremaBoundary.json \
    d2479f802b8e282639b71f58f93b0ec9e5cad30f2067743015376235bb5ddc30 composition/FinitePrecision.json \
    ce803dd48807746848042866d68f65be61a052e927d7c5ff8cf1a8a104f851b5 composition/Identifier.json \
    199937c65d43ef2351382c64bcbb1cee676250fafe5d3750c3c36f46207de69f composition/IndexLinear.json \
    503ad09373d019cf521de92a870faf0c54c387b82c0025b58b4bae9909653733 composition/IndexSelection.json \
    de2c6e4a48a925b402c17cf54707dddff04aaceaf0bb23448ecd38898f079858 composition/InputUpdate.json \
    6481fc4d993be71167c8f53ea194354d61f9e6c6a91d81a441c2f83e809a15ac composition/IntegerBoundary.json \
    f118659cc8cbfcaee34fe266c07fc02bbaad8f575eb469c76c849930fa6d7eb0 composition/IntegerValues.json \
    8da6e8e5cae9f78883249a03e786582d1045456f5808a13613d64cd458aab610 composition/IntervalProgram.json \
    e462b82be1df9e61959767bd2fc4a3e9dfe5727558ecf7dbb9506cfa63da83f1 composition/IntervalRows.json \
    5088997f6aaaab710dd9aaa144790afdffe3f59a2d5e78b4be01484e6f09c8f4 composition/IterationCursor.json \
    742e1bc1d09dea1255e48aefb6bd01c3dbd260c72717c5cb0055d35e48f6986a composition/IterationRejection.json \
    658ae2d4866d0252db747d31b63e9f45f84745e3fd4cb93083eb92d194cd2728 composition/JsonNested.json \
    fdb836c876291e90d4a23ed6fce0d42c154dbe0a6c6135c74789d6b8563a8018 composition/JsonPublic.json \
    2b7dfc48fbf62c0e47607942e485fdf25426fc2ceda749608097f746200e3cc1 composition/LimbDigitCount.json \
    ad23998baf2be36694f5b1d8c224fe690f626d654e61551fdbd91e17bb0801e6 composition/LimbOperation.json \
    fbefe2c1333b048f1bf3c60b2560e8558ba8da90e5fbb985a11802f030ba240d composition/LimbTraversal.json \
    c931bebc03c2c01a8be1f1597f429bcde0b66a4229eb82ad28d8c3b1696e865b composition/LinkedArithmetic.json \
    11e9ff3a1d07fed9e1d371eafb49a3f5642f48833f28df7bb4f13944b9a5326e composition/MeanBoundary.json \
    482acd771b3e9c13580ce8baaa4f60044746836d852c3ea67c9d8733415eca93 composition/MeanDelivery.json \
    43cab9cee0a7b17f2e58a8483463246266e8edaf08be4e987f12aa52127c4d7a composition/MeanDispatch.json \
    525aafcc6dfcd5ba5822faf4152fe00df3400f0166c0af2fc876813a25f3c0af composition/MeanFinish.json \
    d98ce85931bd6a8311d39e79459cac07dfa5c53c21357953a4709d09ca1a9196 composition/MeanFromWords.json \
    44125d9644806b4119db289566c13de1fb23bd657f4ccbde4e6d6a6470749ee3 composition/MeanGrouping.json \
    2f93784a2c59442b4e20077b326f2908f77af87419f0801869c2db1058c90bfd composition/MeanPrecision.json \
    9ad8718e149f3a4102b1f82afc493b1c0268da4b889cb1bd61d5222dcee85d26 composition/MeanResult.json \
    b73ca1b39b5ba9c76c338a0a55b8661305aa23e8e03516daea06f1eb143350de composition/MedianOrder.json \
    aad9dce4af81dbbad6a2823d80598ad11d90f94848662fe176af8b33c81a8a98 composition/MedianPair.json \
    b0dd47e42562939f2546198512316a4793e227751d9af60e55c05ded29d4a003 composition/ModeBoundary.json \
    f1eb75a81e7d7d3c101f1eef63dc9de77550b480acb7eea4e98f2b55b43a5c2b composition/ModuloCombine.json \
    b308c967c5251fb200585393a1b9502942ae36cb58458366c550f262b5a38b86 composition/ModuloMultiply.json \
    cc559c08727eb341d6ccd902c07655ee44cdcf31328686b2f9fe9d1f4a1b44a9 composition/ModuloMultiplyValue.json \
    a8411677820e52b6207fce1ca2c5a841203e47643e16ef22bde802c6efe791a8 composition/ModuloProduct.json \
    2796234a2923e773095161cf2d86ff7d3e1b49126c773859a69fbe01fb8aeade composition/ModuloStorage.json \
    e7a7b1562832918b534d3be7f5f07d8c28eb7d96a92aebd899046db6f8670c10 composition/ModuloWords.json \
    78377720b7e417a5ff53b5a912c68654e5934eb88a3d86936c296d0c93d2049c composition/NearestRoot.json \
    13bd3acbeca0adc3b930908e0a20cc3a2cc5f58e8f8a7a165c822da704f9dcd4 composition/NestedArithmetic.json \
    e233cf9f2437aeb9a753c67a34307b283d903cbe0eeb6b24ca5b0acba8073b6e composition/NormalizeExchange.json \
    e1fb6fd1fab4ef1a2b77b60f775e1489f25d88d6916ea8f429039002d057eb9a composition/NumberDomainCombine.json \
    a90ae9f5589ac6320a9481a0c073a0816c311ea0bde2c132fc1340a7865c828e composition/NumberDomainExchange.json \
    256aece1d9819d1a56b8c01322043dc22bd26b04c3b1be9d53134e47967385f4 composition/NumberDomainMultiply.json \
    d5507be439c1657e45d0a03382bf7370c03df68ce44dbe5fef24bc8a234a16ca composition/NumberDomainMultiplyValue.json \
    54a7f213bc4f7db9fc2a768fd4b6bdc40b7e83fc6d12265f794cab866814c83c composition/NumericToken.json \
    e77cdf483915278896d5971320f6d30478fa73fcefbc5cb4e48fc32a3cd64416 composition/OperatorOperands.json \
    f1ce3c63e35e29fca6953161e3dc24a0f2ae2369e16dc9b529d5b8ea415d76ab composition/OrderEvaluation.json \
    c5baab08680b274d98aafe19c27c72470cb9b0192ba588d6761acbce6bee7f79 composition/OrderedTraversal.json \
    d18c0f9b235a6858f30708209562d31cbb3d499ed539a93b3360f0f101555cbb composition/OrderingAnswers.json \
    ab35f18c59b82aba54feab4d0dafbcde9350bb18b3b9af7666dd57af70e74449 composition/OrderingResult.json \
    ef861763762f0e88767935d0eb434dbe139dfaaf84929e6d1eb323adebee6eca composition/OutcomeDelivery.json \
    1e59b6103ef82f8fbfb499cb7680a34b66db601417768d5f5ac2e01634923cf0 composition/PowerAccountCaller.json \
    fdc9bbcd2412a3657a44d2369ca57a55e80065e0032b0fcdee89b7778f004005 composition/PowerAccountResults.json \
    de5686536f9fbc70d4228d1135f7ab709bce7dc4d803b80fa2a896aa00f285ed composition/PowerAccountSpend.json \
    c86c54c6cc8f9f31118885f00d47964a78e79e46c09cfd6de0ce0c98d694248d composition/PowerAggregatePremises.json \
    4557838b0f69a1451e0039481767632aeba64eb1e8b2f44e5c07e485da272e8a composition/PowerAgreement.json \
    311dc70a56adb9ac4c554e0b072177f86aeb1ae232229065725cad976319918c composition/PowerAssign.json \
    9f5d7059686b459e9bea1df1dd286f23f0592d4146e1692a81727bbd94756749 composition/PowerBudgetInputs.json \
    c16d437209f54d726cbe4afba1307dc825c40cc48aa8e36aa4676fa2f928015c composition/PowerBudgetOperation.json \
    0d9d6fb47e166509fa0cf402b4e22d3f5d52ad0ddae14ce020d54fc85afb3080 composition/PowerCompletion.json \
    7de1e2a08458abf58f7160c9e1016ac76dc5e4eca58d6ffd4fe447c80a7669f2 composition/PowerDigitWrite.json \
    261e108ca4728bfe37f30cee81a59318bed2618d016790770ef4b42c0bc23da5 composition/PowerEvaluation.json \
    8c90a6b39b78ecb7c224a0eec246bd484322cf820f9b0adf0bc310d6e45b25de composition/PowerLoop.json \
    88120599841a637425a0226fb437de1a24b7ebb9066d19472d794f68b641e5c3 composition/PowerNullDispatch.json \
    2396aad64c2dfb4a2eb89b339102782aeeaac6432fdcbd49b18912044e61578e composition/PowerOperationWriterBridge.json \
    5d7afb45017a5af823826acd9339fbf7ea534d811e30aadbd07cedaa9138085a composition/PowerPreparation.json \
    045335d5a44d73a2c72c326721ad989682ea6c45243065c4042ff2e85c7b4ecb composition/PowerQuantization.json \
    8b3d0c85b2c9770ba0f38dc4da38349785f9bd61fbc79103c223a415b20e266a composition/PowerReciprocal.json \
    53e9e5b7d3b812b6ea131a032aa1bc5246c339c78fee44446522da83c9e39cce composition/PowerScaleInputs.json \
    1553a24d93fbd08c5b968558628cf8ce3009806faac7e0a9c926b7c5fe8ed9ab composition/PowerSubtract.json \
    e62ed169766ad16c63e292f9f0359db15b81ac2d4d2fb3c1a53bbc1d019c12c2 composition/PowerWriterClassification.json \
    566a112eb003265c756f264e99502d63b8ee947b4627313b575dbd5197ce9f58 composition/PreparedInput.json \
    bb9b74c33a2689560588a3c47c9bacb977193b03ee13c48cf5cdf62a25215267 composition/ProductBoundary.json \
    50260271922ef57a78cf593eb8bec756eceef0a9fb6ec139dd4c5b6e0cd970fe composition/ProductDispatch.json \
    1a22562cc0e56c2955f8c1e410670358375011a165747e8ff322f1aea9e9c84e composition/ProductReader.json \
    de2bb1c85893356b567d31055c69e5d753fa8b72272192372788ff8764fb6efc composition/ProductResult.json \
    fd878fb35f82f80f8b2a97c59224ef56cdb40cb40b24c966e4e131fd5e36edd6 composition/ProgramCount.json \
    ec3c94019bfc5cd6f4e055b13c18bcb6a115c9af30d31ca57ce22c54bfcb4282 composition/ProgramEquality.json \
    c7be003989c3a711b7678469568316d7bd4fbd9a62d9bb6a3a6958cc3dd63d8d composition/ProgramExact.json \
    890a6f7ac277691dbd5e25c42b8f5522201e6556c4e2bca73df096d1ea66316a composition/ProgramEvaluator.json \
    e85e6b65862aa0cefec2558accba935656e0be2053a8b7b7301562fc7f495ee0 composition/ProgramRound.json \
    115d3a41c76be61bd503591767e8c6d2b63cdf7674a6b1daaa51a88926846a79 composition/ProgramSingle.json \
    516a3d46437617c7f456e418e7535f5dafcf06f8289ecc42a5ee8f9099ab2926 composition/ProgramString.json \
    580dbc3f4b78653ce237e706748eddfd0a3596a13a887e7ebd929451ed9487d9 composition/ProgramStringNamed.json \
    a7814b8bebbf94d7ac273b9ba88d0f327c3656a4ef0081db92aa6d5a35f0a3d3 composition/ProgramSum.json \
    56177a5a8788fd37b50952244d4ec3ff7148ad6a2e5bf133266360c484902ae0 composition/PublicAggregates.json \
    382e5d6e65ffe71a0a7702121b448e51f091464acb562e87d154b93b25f1674e composition/PublicDeviation.json \
    4b717e96f04b2a3d9f104d8dcf45b85bb6058a201dde6f48686381194f5c5a1a composition/PublicSum.json \
    cda6caea54ff6b7c619a701626fe444d4207575912a7bd3285c32285bb2ad43b composition/QuantizePrecision.json \
    f90b17fc1e2b293c021dddeb047418be16a15fc206eb8f07d0d48bc7450606a8 composition/QuantizeWords.json \
    7b16852c7f1f8c4d8b5b98616f066763bf5952559b6a2d3a99631a19851ccb04 composition/RankDispatch.json \
    c52fb43e4ad7762578bb8113b93a3d47834dff5acf40006e84aa6205e2d43d46 composition/RemainderPrecision.json \
    11c91b5dbf65f46838bec8e7b54433d0389353416b6eb81913f4d3a25f90a53f composition/RenderCharge.json \
    69c3bb2ba3dfa9aa373cdf7911a27849a4f780df9f18fca597b430b836009a8d composition/RenderDispatch.json \
    ed5b0e4de6462b6086e192454292bbbfd453b13ee99be7cb97ffc3e39fa72711 composition/RenderValue.json \
    04a7c0b77d44542cf2a0c0e1de5f8db399dc82eb8fe6788d2e3236340f536966 composition/RepeatedSample.json \
    03657dd0a3c6defeb489e091c15ae8976fb9516f64c6a9e3ac49b56f01941cc1 composition/RootDispatch.json \
    ea87169f63066dec93d5d5f05576c3b2b5567b9cd1ca8f7e1b9ef849700f09c2 composition/RootEvaluation.json \
    cb43bebfafdd907ef802cba1b344903b9ab80d0d15ea9627707a3d8345269fc6 composition/RootKernelCalls.json \
    26e210eb29932c81bb0266e3d717082e23ff5c610148c13a67807e56067efd34 composition/RootMidpoint.json \
    72a04312005b56b1bf571507fdd4706f7f3a4c0b75a517b4c462213e6a8edc23 composition/RootArithmetic.json \
    5da0af1b879feb8b291182a02f058d9cd3ac9f5462155d01afa1c195c6288146 composition/RootStorage.json \
    edd5c96723ceb5333ff85148b38df5ca6d8349d4eb137dc0a61d850669ae098b composition/RootTick.json \
    c14ab009dcff5b3f03fad5fe316ae49f940e8a755a85bd0108ed5171859aed04 composition/RoundInput.json \
    cdac1321482a2386d25af101d80d84588e40aa148f5f12da57daf61dc4a8add0 composition/RoundedPowerComparison.json \
    de6a864b8d9aec4f37a2505d03faeab09990ed45434d1ec333a0abfd24823177 composition/RoundedPowerComposition.json \
    563a776bfa8b7ed75139526a5fb5aefc87a7c53b8fcbae417a170e95ba649b7e composition/RoundedPowerDriverValue.json \
    e3c9dbce4ce04c2acf00cdc056b97e494057d39d694166ca0967ac8233d1c6f4 composition/RoundedPowerKernelBridge.json \
    48c99cc4a7d6913b0b5768fd22574a44a07a44a28cc07439a37cac5a2760281a composition/RoundedPowerLinked.json \
    547ceab610a16e11506c6c817d5a356854fe3a3684c5a44024dc64214f32945b composition/RoundedPowerOperation.json \
    fed3c020fb971281f7cbed3523628ed4bb8166d6857dbff3fe00ca2e1367fcff composition/RoundedPowerRepresentation.json \
    6e767fc3872667249d4e98bb54bd50b4ed7119b920dee0003643d3507619406a composition/RoundingStorage.json \
    519d29f1d0d8167f38aca5fc7715395101878c50bed2f001a3aa42ab4e4a6ef0 composition/SampleRatioIntegration.json \
    364d18d74b6e4670512700265146c5aaca1bc05dea8fb4af073448851f16971a composition/ScalarDivision.json \
    7d40acb873749663ea6cce12d8ad9e81856056709fa3b87d4a29f6661254b40a composition/ScalarEvaluation.json \
    88327efcf9187ca5ae9607637cb3b6f172dc6181460248c4a164cb0b91970678 composition/ScalarModulo.json \
    7cf2d047462a43f8d6b845015b2dc3631b57dad2e8b2f1f36f80ae547960b551 composition/ScalarRound.json \
    1a69d436b6b66ac5c6459fca38d8381532acbecf92521e8950e452d971e4bf2a composition/ScalarSingle.json \
    8002459f03c065d6c63845b709ed62838bce716b7e0efa20ec49099802d39b0d composition/SeparateTraversal.json \
    8c1d177ec036ec7430ff24ab31442b6e09a5ba9a66445bb5eab2069cc3877137 composition/SignPadding.json \
    b01bb7aa2fabc30197e708466e570af2a06e9105fc101fcd555fe9974ecf40eb composition/SignedTraversal.json \
    c8e4d145c1e782f6e3a50d8c9865bd2a6d3328103c290a43e3a58dc2c9a7bbe4 composition/SingleAggregate.json \
    831394bd36a5322123008f4c7de96f26da0726711565180d5a672bf9289f0d6b composition/SingleMean.json \
    34b46c873279d5a8966a3237a5bbe74a23706a72174fa791cd6c97f875841590 composition/SingleProduct.json \
    bbacd7296fab677a6ecdb2dfb2a1c03fb5a532463d05fd51fd76629da6625959 composition/SingleStddev.json \
    c06f9533988b2af459e05129c9f1fd3d58aeb6f8c8d562ca343893a0e4a05a77 composition/SlotBinding.json \
    817c0936f84ddacd37fdeb582ed702fbfc67ae2ca87156d8fb69cccd9549df1f composition/SlotHasherReturns.json \
    2df435fbd20c02366ac2fd0e58026a71b23fc725dc2fecf318ad815fe306c0c6 composition/StddevBoundary.json \
    27e01039f98f2f6d7130076972d55aebc4e333b86fbba3ebf94708666f2ee13f composition/StddevDispatch.json \
    7b5a62b4af67420b7a583e9bc31bc5a2ed29cc820a291f7ef4acc9257ddc93ce composition/StddevEvaluation.json \
    a34fae789eb0fab2d444f18594e197176309ea11defd23e753d690d9211e1510 composition/StoredRoot.json \
    5d5d0730f2bbf7906c2ed0ce403b8e733b208d5876eab472f1a49bd14baab0e0 composition/SumDispatch.json \
    9a52b9364e81e1a81d88e627ee0f15373aea77e38235a4b3de80b65dcd5a98d5 composition/SumResult.json \
    c77c15582211f014bf5a7938f59a1ac2cec2395daaf6c7fbf3964beae483bcd3 composition/IntegerProjectionEndpointAgreement.json \
    0f73b04f0cbb3c6f21e9e0e9d55ac5dd6adbb44999f59eba36bde65c6eb01713 composition/TranscendentalCaller.json \
    e10f0668d17bfac24f820751e2119682d8ae45fa34f622932721a8cb83559113 composition/TranscendentalEquality.json \
    6d6efdac4512c5416cf2f10f4d37993c95c16fdd42399222370d7b380c1afc9d composition/TranscendentalInputs.json \
    aeee7dcbc1f14e33c16e095342391494c85d2fc452ab438f0a1307e14555f2de composition/TranscendentalStorage.json \
    5743b159780b94676362bdfc321d13b0d1adcb9e9625c0410e046e01e9b84284 composition/VarianceIntegration.json \
    03169b37caf12f6f053d7449b682b945820133d17a535023e28dc9134557464a composition/VariancePreparation.json \
    ef7c06f4b5c80eabd050b016328cada68d8dfea44ec2549f60737272580b9c9a composition/WideProduct.json \
    603bd5862436f28a384be781c68794834fece5791efc8fdc25588b32efc453d1 composition/WordDivisionAgreement.json \
    061981f8637b95242f6b36bd87198e44cc137f6c7a37987fc9dae0fa6297d801 composition/WordDivisionArithmetic.json \
    5c4ea717ee0e1604317bfb739c7c1c7c2e9f76cfe4670fcff076fd9549165de4 composition/WordDivisionCallers.json \
    2ef4865b0755a7b0a1fc43572c7d279cd0ba8aecfa1bac23857c251f851fc3a6 composition/WordDivisionDiscard.json \
    9faf794e72ea5102a726e62a2c5b3bb34537d75dfe7289b04a3bd9cbc890ea56 composition/WordDivisionProjection.json \
    1ab2024889d138bab611304b7c8297de8be3162cc14adaafb536cd61b13a1bf7 composition/WordDivisionTraversal.json \
    f26ca3a06f633a03ec8f2c179c3ec5460dc1ca1fb80683d747199f8f8d36f917 composition/WriterCapture.json \
    3adaf9fe9c3e1971a9f86e5ec3a024671194be227b7f5ce8af80696fffa65fe3 AxiomsSampleRatioIntegration.txt \
    ec8154653b221a64bc2be83ce6d03df9502903db6af82994ce1f655ba345c60d ExactProductPremiseModel.lean \
    569e61d27a64f941652d9ff704179ecb0298f50113142ac658ef716b8d6fbeac AxiomsExactProductPremiseModel.txt \
    40eac039196fad6e8746e63627d4f41c062a13567d2c85e2246c81b2d13d70eb NormalizeLeafPremiseModel.lean \
    5b1be7c5bf5401acde9f61ee6e2e82848b74199bef6a220003302daf2db927fd AxiomsNormalizeLeafPremiseModel.txt \
    a2c0d289e9e5405c8c6acd936d194838b93a07bb243ed14fb1f273707952b49e SampleRatioLeafPremiseModel.lean \
    6d459407743aff897219c6fc340169e37cd6beec98a1a10c886f22104efa1288 AxiomsSampleRatioLeafPremiseModel.txt \
    61d82b70afa1dd4389f7d17972bba145b52921b6472d67749be6931272312ec3 ScalarRewrites.lean \
    9c67281b2b8796ceb081f5abc9e53ac667a73c30b7e7de8872fad879bc7a6151 Spec.lean \
    dc0fcc9ad46be72ec22b2535dc8b437de51669487485e87f3852c0dd24d070c0 SpecIndependent.lean \
    53cd7fba9bf40f5ab943829a823f6caaaf865a941afe2c4dd728d2d863e6b4b1 extracted/NumberProbe.lean \
    93e4b92de682c7283c771eb2c99262f3cc2f0afea3bd9f3532f5f3fa8954fea1 NumberCompareTarget.lean \
    d017b8be497c9ec2fab43095bba1e05603045d035b80539d54553e2aaf9945d2 NumberContractDefinitions.lean \
    2e3c2e0cc6dac2dcda721f5f2b911407fdd9ed90d0c11348606b959a06fd3be1 SpecEquivalence.lean \
    f837cceabcc59b0abc943d5b810cdf9e2b3af2c835fca56abe3a992852ccde58 ExpLogShared.lean \
    3f8a65f1c71a475b8b2b4516e72aa48315d5f8d54f2604409cc912a433b32ac0 FinalStatementTypes.lean \
    1679042ccf2d389f5c455674770f06fcc3e3ba3459dc6ba0da78cdd63b8d248f FinalStatements.lean \
    cf532880f504b352cf288100d58de68f58e3c4c6ac30ddc19918ac368a435150 extracted/NumericOrder/TypesExternal.lean \
    809624d6f458cf419f51bb016fc41dc0290b2312c290e07e4dc790e888d7e010 extracted/NumericOrder/Types.lean \
    325199db3e734feaa935e669b625caae1a6e5fd5865e2766cd5eef19cb677d28 extracted/NumericOrder/FunsExternal.lean \
    aa72643c6bd0bad9096af34d569267eb74dc26ff785a9a5790b945c03e5f31cd extracted/NumericOrder/Funs.lean \
    75f08c42442f960cfbf5a11d674ca5e920e8c2d6d33e89daac8c22fc4b419cf7 DecimalOrderSpec.lean \
    c05e8d8a5430d0e9cf55d1d20c6a22e30918870d0a01039f2449aa495cf23c69 DecimalOrderSign.lean \
    a288371014ec836fed7df29588bf189d6f76093c6aad9d8cfd84001b049ce04e DecimalOrderProof.lean \
    baf91ff319170bea8b0f4a4bbef6250e1f3733c9493416fc75c08c69c8572199 numeric-order-external.py \
    d42e6100451e4016a401e54f5e50d5ceb6797b6dc547437468cb4408a242f906 extracted/ComparisonInfixProbe/TypesExternal.lean \
    5f51845f41949fe39faa45835f8899bcb3d01fa9c18b9d4a9b0480f2a328edc3 extracted/ComparisonInfixProbe/Types.lean \
    26f77d30f45825115c212fbb7613fe2146f64a64af364fede7255e72465c57e4 extracted/ComparisonInfixProbe/FunsExternal.lean \
    e980d902502d9fde33b8424018ab8c7d91de38fffbd942ba728c1b5f8d063d81 extracted/ComparisonInfixProbe/Funs.lean \
    95d1d2187ff420128a86fe79460f2b81a1bc13cae8fff85322a7c22e3603ba40 ComparisonParseSpec.lean \
    2ad5974418f60697ce1bbecfc606b096ed5a5776dbbacb994ce7a36788d70835 ComparisonParseHostSpec.lean \
    ab4e0b581b2d745d781b440f2a1cef0dc8c8df206480d24c2986727c7e879eb2 ComparisonParseHost.lean \
    5affa56a4371c88c96ee6adc847ed6dad9fb9e0757d1e45bb8a14948090b4ace ComparisonParseActions.lean \
    5c5c9b72b33b73c2aef312f48d0cdc9596d9037931229ed1516a450389154f91 ComparisonParseNode.lean \
    a1858b06d5b285800e2c9836319a8e57133eca482377e49c61d12a4b295bbb72 ComparisonParseProof.lean \
    d334aa9cea46d09a9d3661d281e8e2c02ab86b46f1e95fa9ce82ce1d0ca35d89 EqualityOperandSpec.lean \
    0065bb864da58373a334caf540b7ee3cb9a612fc0304a58444381e7d390adfdc EqualityOperandWitness.lean \
    25f82f09037559545c107cfbb6bae7f7926192ec6eecd0060dc1f29307ee51b6 EqualityOperandPairs.lean \
    26f15743046e85c2d7130884d2a02ed5b42ced7d46046a8f5f9f6656014680d3 EqualityOperandMap.lean \
    5b50e20f9c172278556cb754b3e477cd65dbd18f0cd24fa1c778d0316fbb3deb EqualityOperandProof.lean \
    f914117edeea93e866d02acb92fe2e1c30d4d9d62ea27bbfe91185a49797cee6 comparison-infix-external.py \
    52161f19d409900fbfc17ee5abec01db5d7e183b780c71974422795ca4775b2f extracted/DecnumIntegerProbe.lean \
    11ec04c15e6169dc135f5b13aa67d6a7272c2f9539d62dfe70b064a31b137608 IntegerProjectionSpec.lean \
    b5bc2ec8ba2e1eeab11a2b71f5a18af3cb76d3f073488f66d50ff161fde3c4a0 IntegerProjectionPremises.lean \
    b4c34c8cb0067d9f4c46195ffed5128aa5c2acd3741cd0003af53a2a60912a82 IntegerProjectionFinalStatementTypes.lean \
    02dfb06c1fd275735d3f7bb2f8af1e4b835006d70acd547dcd6cb08a28dcafbc IntegerProjectionSpecIndependent.lean \
    1f1a04b99e8fb1ce9ecd896c3303356e4a87ab87cbc9a7c02f98224ad449f9b6 IntegerProjectionSpecEquivalence.lean \
    cd96e265dc40bb5a727f9172349a0e70e13720fb9ede1293ebacc003072c3bcb extracted/NumberDomainProbe.lean \
    297999404c5a348a16426695262760335ede171e35e28d77b32547d707df62f0 DecimalTextRenderingSpec.lean \
    23e239cf5e036f2b37fd814bbe4bdf8a1b67ea82bfdc6ac3f491f37998fdfa13 NumberConstructionSpec.lean \
    ad0818dfbad946b8a1d364c3ffdd35e9e0a38f4003032ca7c6245320d8250ab7 NumberConstructionAxioms.lean \
    35253ca759f0544ed8e229a2606779b4fc26ff77a7c166bda073ecf5d901648a NumberInputs.lean \
    cf7daf8ab095d953bc67f76523a3473e9fbb0248f1d7adab085791341474419c NumberIntegers.lean \
    2e340afc3648c9dba217c3e9ac3e43e7b0759e409145b41ef4505b7d04ab64df NumberPadding.lean \
    c1237000347507cc008e749a537940ac968de453467aba449b475a12968366ef NumberLiteral.lean \
    ae31e382b4045aac595245432a5fafbf35d416bc8c5a35a1ce8c2bc7b5eee401 NumberConstructionChecks.lean \
    5947caae40713ff23bf0b113759c68fc78be2ce925b5060f769e05e34a8912c9 NumberConstructionFinalStatementTypes.lean \
    e0a1c9bcb29f676ee5466299810a1db832d66cae01e3ea27964cdc92e8cd5970 NumberConstructionProof.lean \
    af9d49325037dbd53f264535f664ab3cdbc734c9ee41211a46f02344177869aa DecimalTextRenderingMath.lean \
    8db01da20a59a9fe589634791733471f0113be371b5ec0a1e07ae74261649183 DecimalTextRenderingPlacement.lean \
    bed353e071e0644d0b188ecc9b6469d178ddc0c8656f94584385131737d0ae2e DecimalTextRenderingDigits.lean \
    eb76ff65e49f05372c35464ac433e00e57035c027b3a1ec2c16bd6b7fb89cfd3 DecimalTextRenderingHost.lean \
    f18cce61507dd4881cf5dd9ba80e96340f656ab6931b3ceaa847f5351fc6f248 DecimalTextRenderingDomain.lean \
    7c9c8381ae4334e14518d4e3e4ead1d0739711b0ae52ce08e48aa7debb2e32e8 DecimalTextRenderingPremises.lean \
    0875b8af6badda96e93ed3ee382edc595695b168660fa157248f4131ec0acf20 DecimalTextRenderingFinalStatementTypes.lean \
    c54adac16892c55d8169602a028036e0b59a22f1019be508e9fa315a72db0802 DecimalTextRenderingProof.lean \
    59f37d9c214c90bfd94703208eab9dd21ab50b6311489075c966c8c4c4534aef DecimalTextRenderingChecks.lean \
    7c520a53593cb2bd8f5584b848a9da823829d188af3b7d5191ce416e531e9f60 PublicClassificationSpec.lean \
    d5293d66396d2923de5ad512d70d815135cfe59a55e2b325f3666a94a6210213 PublicClassificationPremises.lean \
    5ed735408941b0093a37ff8f6c88d21b37c724c0ea3200a5790dbef0b788f50a PublicClassificationFinalStatementTypes.lean \
    025657fd964a07b70225fef0a7cacab202c39b13acec1d2c5a88499767c64f30 PublicClassificationChecks.lean \
    da8c9639bc88b160b47ab86d1c19b16566f140c48cad54f3a6c69fc9d3ae3f64 DecimalNormalForm.lean \
    915d8bec04895fc33c50236769478b09d51da3e4e7666ebce65d857ea90b02a1 DivisionNormalizeCanonical.lean \
    7a5618ee8e2af4164835419c6f84213a993014727fe2f019c720baf1b67567e2 extracted/normalize-words-extracted.lean.in \
    29d1027fb08c633a0a7cc87a89a60253ee6b228687148cd73ce4173e77563181 normalize-words-model.py \
    ef2cd713e07ec1ba8d9786495f38f3b640926508388781af74fb5ccc4280aca4 NormalizeExchange.lean \
    72c4a0a886e8a940ca685a9bf3f6a2e1cc2ac5c097325118e03f32a9481e0e95 WithExchange.lean.in \
    0151cfde3beb72e7592c40057d2d3d6ac44a4236af59a45351160b22711381ce prepare-normalize-exchange.py \
    40a838c223acdaef6b67139c179567fc5b11c93170992c0faed31faee6313286 ZipWriteback.lean \
    2cc9897bfa587c0d2fe2b6566caef85903e4fcad6508f80467a89412b887a9a8 BorrowedProduct.lean.in \
    ab5041fe5ff82f3f91a49dda10be73ace36033a1f76b50bbf4b3038c3b4a59c7 MultiplyValue.lean.in \
    b5d4adb07bfecf5999c9162003b6c4cda245313c61473071c375115018d78cc5 ArithmeticProduct.lean.in \
    b9430f03994ff4d5d9d29bed108e037f336a50770839dc12ae3cbfa1fe08d984 ModuloProduct.lean.in \
    da37e6958850531196de4701db075da2a29edc17afdc53a58e4c4c5778a5e3f9 WideProduct.lean.in \
    e7f96664bb58e468a5f81beeba006a2690949e0407c3465684fcb77e2c0f4503 prepare-product-zip.py \
    f98a60d40d7cd2b0c7cd57ef02ef157198b35447985cb5d5a82ff354204822f3 BorrowedCombine.lean.in \
    0fdf9368a38e72a62a1ff79fd1335400e930144705546999c0f1d0e063857c93 prepare-combine-zip.py \
    46fdf2b24979a60c97ce2a71ef7660ddef7e3b2852f920054d15445fcad3c9df exact_arithmetic_repairs.py \
    8c71cf7fd8581b45a116eebdf82e5d1b70706325277e25a7dfe9b8d35a6258c9 check-repair-ties.py \
    fad4329cbf386396bc3f53c105802dc6e05719215cef1535a79f0b0cf7def550 AxiomsNormalizeExchange.txt \
    0414607ca83b86ccc03a153bd85422a6e9054c7aeeba3ac48b18e27e514f4c9d AxiomsArithmeticMultiply.txt \
    0414607ca83b86ccc03a153bd85422a6e9054c7aeeba3ac48b18e27e514f4c9d AxiomsDivisionMultiply.txt \
    0414607ca83b86ccc03a153bd85422a6e9054c7aeeba3ac48b18e27e514f4c9d AxiomsModuloMultiply.txt \
    3af9a2ff31f878fe2a8f591b65f45178abee5c0a83307df2b0f82f7572bcd8c9 AxiomsNumberDomainMultiply.txt \
    eaa0cc557a0d9e388e6fb0df7221d3789bc54667c201ede6dfacd053cbd06109 AxiomsArithmeticMultiplyValue.txt \
    eaa0cc557a0d9e388e6fb0df7221d3789bc54667c201ede6dfacd053cbd06109 AxiomsDivisionMultiplyValue.txt \
    eaa0cc557a0d9e388e6fb0df7221d3789bc54667c201ede6dfacd053cbd06109 AxiomsModuloMultiplyValue.txt \
    5443a5f46d263a2db1d4d79375ce26dc284baf82f4f2bab33ab2aadbd20932d6 AxiomsNumberDomainMultiplyValue.txt \
    0e84142b01752a14c9c526bc8f4e48cd4adc236d5deeff6d169324c90a0f4791 AxiomsNormalizeDivisionRepairTies.txt \
    491c8e3f7aa4496eae3972643cbc8ec726b7b7c9d874f1bbcae72cfc8c3d61af AxiomsExactProofRepairTies.txt \
    7ffb1e4111fdcfddb50b7b86deecdfbc5597c60eaca6a8db51fe99f26445ce6c AxiomsIndexLinearRepairTies.txt \
    ccddaf814ce3f384df33153e7626feb67a15703c49b96d1810190b48625999d7 AxiomsIntervalProgramRepairTies.txt \
    ccddaf814ce3f384df33153e7626feb67a15703c49b96d1810190b48625999d7 AxiomsPowerProgramRepairTies.txt \
    ccddaf814ce3f384df33153e7626feb67a15703c49b96d1810190b48625999d7 AxiomsEqualityProgramRepairTies.txt \
    d051f64d1ddcbfe83733421ed042a241426efa5fa16ed9eb8d31e26b4b79349e AxiomsArithmeticCombine.txt \
    d051f64d1ddcbfe83733421ed042a241426efa5fa16ed9eb8d31e26b4b79349e AxiomsDivisionCombine.txt \
    d051f64d1ddcbfe83733421ed042a241426efa5fa16ed9eb8d31e26b4b79349e AxiomsModuloCombine.txt \
    ec890dedfeb5b8a204a14119a601e507441e6e5fa0d5a6279d420338585305f2 AxiomsNumberDomainCombine.txt \
    d709bd6f6e32b62c1cfa97c17a396d88bee781c8a84baba5890c7fa1a4717a7f AxiomsArithmeticExchange.txt \
    34ae21fb49afef580f0b1be68b19fe03709305fc0bc920c803b3332307237492 AxiomsDivisionExchange.txt \
    f0a6b5be2c9541dcfa74894bc8c55539bcf1b7b58e213655909f5f2f32d6dc73 AxiomsModuloExchange.txt \
    65d2f0e919495e0eaa9711ea57b77c7146660e7920e8d0f6d1e7e86c65e3ba96 AxiomsNumberDomainExchange.txt \
    b088e14703c3676867c66f49100bbc20afbf44159ff75886231ab4696e3c9f77 AxiomsArithmeticProduct.txt \
    ad1ab720a7d14eb9b2465ebaebc842472dba6dac525097febc7d728bbb807b82 AxiomsModuloProduct.txt \
    9b27d44233e3c57033d0a6f118b2b23bcfde0ad9a1a279741e81595f2ed82a85 ModuloWords.lean \
    12ec1b51e18dcca086fe858e7115f537f980d543619ce93753657b67e3523858 AxiomsModuloWords.txt \
    183aa2f9f2598bb88ea3dbbb873eed75740db2810c7b7c3a0dcc1d4d399eb0ac AxiomsWideProduct.txt \
    e20963eb8c44efadbf21a9e48ef520f07d5d1ff14614652f2bab140a46a8d6c8 normalize-scale-reference.py \
    8904925cd44288848816754380ea6cfbcdde19062cd7f46abd5733894e935286 AxiomsDecimalNormalization.txt \
    b8a01f9e19ef700fda0d1bb201270feff36b5a6e1289b70c909380cfacdc0ca7 NormalizeWideRefusal.lean \
    bad380ad43c10d53661184a41829c3b5283038de4146aa1b9d348a670f45e627 NormalizeWideContract.lean \
    fbeac10f3d65fcad4877d4bd74e581c51e746c8d3f0502d0e462482572579531 NormalizeExtractedBridge.lean \
    1d854f8a6a0d5b6582dc82e43539d5564efae0b31b38549e15de790aee763985 NormalizeResultCorrespondence.lean \
    3af1d006a9fc05d99c3945bec09c10611b6f11eab8c144a48bff9a3e11e9eb59 NormalizeArithmeticContract.lean \
    300a33dc9e2c716bab8dddde992b322969b89730ee0f7cca98d3542337e69963 PaddingRemoval.lean \
    a30b873e123196c8030f01aacf2c44a331bc69624cc3016af39822305b0a265c port-exact-scale.py \
    05e434eeb6da814a775fc1494407d0c9563064d2ad051cac71323de60ce5f967 NormalizeArithmeticPrimitives.lean \
    07e882104e7b1c188182adef5391e4a101692de18711afed2245537cb5899c72 ExactArithmeticWithNormalization.lean \
    e53d596218ba490dbd4615042f028e0f43db00b70c665df024c745db43669757 ExactArithmeticPremiseWitness.lean \
    a5832788453947df47b5b40b4827a70c25755fcb8d4744378d78d1ce31adcb41 AxiomsExactArithmeticPremiseWitness.txt \
    bf8f3f12be9d59db9c1ba8e43707f0bc995456bc8aed7dc5f2a3741e2f852dc2 AxiomsNormalizeWideStorage.txt \
    feac88c16df6e8ae518dded3ad6dd197a6e75b359bd4da291aa6167d01a6a542 AxiomsNormalizeExtracted.txt \
    fc13f5b7664e592b52f4302eb6d8723c8b9b68ca8a03951d5cfe240906a6e6ce AxiomsExactArithmeticWithNormalization.txt \
    c0ae9b664d60039af659aab8a38440c563d2b0175ad79f1f27a2db3eb67f41c3 normalize-division-reference.py \
    431d5ec2e78a5f6990e537dfeaf22d720b88007cd481f5415956f9d51e8e21a7 TrailingZeroWords.lean \
    c569417df52d8f94d2703028cce47631e3a6301d5cd4909a2f6f686b77ce3e2e TrailingZeroRemainder.lean \
    a0c2e182bf4d864371d1f8d10e22bd1c396078be76553d3cb4cd28acdf935986 NormalizeModel.lean \
    5749864fc2f3e86e1cc227d5051422e89b30ff428326a8332447627aa19e0a9a TrailingZeroKernel.lean \
    0b489c47de0b45f87077dd234f2a6979147eaf1f0a2a65322fe554dadeede6bf TrailingZeroPadding.lean \
    2979e554b3073f2fa0812a2c2c085ad0addc5196253adb213d57ce4e93388a26 NormalizeOuter.lean \
    820e4259287fbadfd61f0ed378674b6107e5cb8eab561671e82003c7cc53939f NormalizeStorage.lean \
    4d0bcc5eed706d9804acc0c0c1a096bdaabb0d76ab61173b380c2cfeac3b9756 NormalizeTerminal.lean \
    1000b02ad5de47b3939224768b9d34cf91c4f3975ab30ddcde2199e3a9e2c384 NormalizeComplete.lean \
    0d86abeeca84ed9564a32a303c8e1239ab5292a6ead8ae7b3616768582dab80c NormalizeTrimLink.lean \
    6b330152379c80332b3423fe9eadc293872c8dc106cbe2b29e7bef3f789b5d88 NormalizeScaleLink.lean \
    bc522a23a6b5ba4d3d9698b2264ef2513c643c098880ec27c916952b3defce58 NormalizeProof.lean \
    d691da5143807f0cbc3b6c18d1d188860fa1f22e656fea57a31c0033ab13a811 WordOperationModels.lean \
    47d51cc687f4c5b0afbfd6bdc4cdf23e662573a8d675670670220c73fef6aff2 NormalizePremiseWitness.lean \
    6937d97314f04720f0b738cb8597fb4f2bca82ee5061578d4f188daf8ef7b92d NormalizeWideExternalModel.lean \
    e13e4815c3fdfc9f5a9cf376abcb46caef091a92cb8d0239cb5ea89df10b376f LocalNormalizationAndDivisionContracts.lean \
    a3eb4e38a917d589bc7e6c472aebcb680fcf529af150ebc2d43f927f7fa3f109 AxiomsNormalizeExternalModel.txt \
    09c17fadd3ca916b5ba55d81e6f0e0dc1031e4b6600e37d09dfad2ba5a2d9c7d prepare-local-scale.py \
    457bbb26f66364a951dc51a1b1e5c0f5888ef16f7d8183b5d293de412640a9c5 AxiomsNormalizePremiseWitness.txt \
    67288712054b5a81a7b19b8817e773a5a765aabb52bf228e6a6217b6079efe1f PublicClassificationSpecIndependent.lean \
    d1f9c04665aa0f9d88f3477a4a4fe956e77bd36439de8d27dde70f24f8847016 PublicClassificationSpecEquivalence.lean \
    52be3790e768a898c364841650bdd42d0435748a2aa1e51f1618cf5fba9eeb64 PublicClassificationProof.lean \
    89fc130f40aafff3945029a62d1d9b9a383118dfb22f805703233a1bac1868ea extracted/QuantizeProbe.lean \
    a540e9ac22d3134b5bd7094e68c4dd6833ab1b61833aad24e01481cfca4dcf28 AxiomsQuantizeExtractedWordProof.txt \
    8ef1993eda1acac1e0847147ef847ecc40c1975ab55af367bce01ff7e5b2d8fb QuantizeExtractedWordProof.lean \
    5e0f2ca346c8ed0e2bfd586c7fc09b4ba715fd0e63b6c93ef823ef07846243ef AxiomsFixedDecimalQuantizationProof.txt \
    fa9839649ab1173fcc05f7abbc470230974c6e21b2f77af3f3c83e684bd87ecb DecimalQuantizationSpec.lean \
    5f5f3986042e27b5c87e742f33597d5613ce2474166f450991effbc50f9d9836 DecimalQuantizationPremises.lean \
    3298464a4f67bf51abec6c4126e1f440f9e6475084fe05166d8ae673a155969d DecimalQuantizationFinalStatementTypes.lean \
    68894052f0f5fc998177d7d3dc4323fde1d05bee8e8e80ed05cdfd90efe4db4d DecimalQuantizationChecks.lean \
    079fcbf979540b555d17c44f68083265a640ef2d78b6720acf69824372553a3b DecimalQuantizationSpecIndependent.lean \
    02005c0d2a537fb9dd6ae75855a3e488e75b7295227eca50f398ae75041da634 DecimalQuantizationSpecEquivalence.lean \
    3ad32b7ba0e74f3582b78eb743596ae0d380474b34ba76794e37c2612bafc525 extracted/ModuloProbe.lean \
    b81bde588d39051e9c17b46825a3f53725048a0c83dbdda3cb91736ea1c082c4 DecimalModuloSpec.lean \
    180ad06b54aaff7b5ab04d7a419de4883f4ef2cb26887615a1f686591bc5e14d DecimalModuloDivision.lean \
    739bc045b3b15cf8bbe8caed94d8c0cae28d055f39b2e7479a74976c6d1bc423 DecimalModuloPremises.lean \
    4bd188e75db8fcc6cbdba4219ff59795464e28e74e3eaa23a1610fc3007cd1fe ModuloPadding.lean \
    4ac190d23ad366b0caf35d94db0b071315cb286639ae018c493cf850f43aa83b DecimalModuloFinalStatementTypes.lean \
    c1a39db4b8d0216600f5b4e54707bee2b16dff79c82f757f9fcc02da05bcfd7b DecimalModuloChecks.lean \
    ea25a079b40e6118b80f0a943c867c9df92c96b7dc611e5914612a230cf3ef93 DecimalModuloSpecIndependent.lean \
    ff86af45f8e875b24c039b6818181da9e20eaa2535ac266fe463042833583c06 DecimalModuloSpecEquivalence.lean \
    f09841ae69472899d692b0ac50fd3ee25b87cfd1f1b30194ff34a811b27b1bff extracted/PowerMultiplyProbe.lean \
    571e360a16c32a5be29ff0b997e9769a455f2422049ba4b1311a9e763b775beb PowerPrefixMultiplySpec.lean \
    78246483fb6f8876cf2ead17b5d946a5cfb06b5d7fc6f7683d7ee63b85d1d089 PowerPrefixMultiplyAxioms.lean \
    9c8de47faff56496913829d03a3d0eecfb39f5282247e76b036e633c42ef0ca0 PowerPrefixMultiplyDefs.lean \
    6aab1b9ce39b2b188e8b500e9761d05643937e2e613f56518560f33da189165e PowerPrefixMultiplyMath.lean \
    57c511daaee3d78341e25b4a14b486a0f8be728771f3d428b54a28ec33905231 PowerPrefixMultiplyRing.lean \
    3b2c2d4cf211907576615dac14696efe6e9e6a2e37ef37dda3c6db7016b2170e PowerPrefixMultiplyStore.lean \
    7c25de48a315083f2b9bb677298824f09170eefc1db3baebb832c56910a6c1e5 PowerPrefixMultiplyInner.lean \
    19a7b4ad63ba3720ddd4efe45efc8717f8d5e009c9977542e64e06799ec693d6 PowerPrefixMultiplySteps.lean \
    66e259b97ed4dd0a7e73240fde0e151dcb25bbd3ab4c2daeb95dad6901eda71d PowerPrefixMultiplyCarry.lean \
    39e34c2d09a50e5f9b3116764bf00b3318329581a087a3232feb4a5da70d807a PowerPrefixMultiplyOuter.lean \
    81443ae89672b4ee857ea4891e24f016c0cac81a3debf3aa393ec18f4a5f1290 PowerPrefixMultiplyChecks.lean \
    83a6e841a88ff9e45eea84779ee534ea4e4c9593209a2baca937105712ffdc9e PowerPrefixMultiplyProof.lean \
    ed46b30115273db523a06fab4e04f6777444b67c02da2fe7159ccc936b309a7a extracted/BoundIncrementProbe.lean \
    5e7a6a52deffd69af40d4a3fbf7a457c100fec4179a07bd814278182378a3350 BoundIncrementSpec.lean \
    0b90303aa60b2825b6cd80c60ebefeee74112325396b769a163401b7ae17c2b2 BoundIncrementFrames.lean \
    266a5f6dcc47a8aa830c987cf3a89f2a053d40c2ddcef829fa21822cb71204de BoundIncrementDigits.lean \
    1d6adca3702838a75582d17e802956f31588fe855b2ae03b408cee5fd9a7b576 BoundIncrementLoop.lean \
    ad5e8429c3aa43c76ca189642aeb4314e0afac3c8dbd8f9eea443a34dc417143 BoundIncrementProof.lean \
    0a10efed8b1521bdb28a5877dd7a0c83823fad858f836cdde54b373ce34383bd AxiomsWordDivisionAgreement.txt \
    8a06004e82bff3d0d6d3e468e7d7c910f55f0341f525c18cc2e07f24622aef90 AxiomsWordDivisionArithmetic.txt \
    1be09b6bb073cf106c2f5d8be166c8eaeae14270b0adc2b15eca8ce9241c8605 AxiomsWordDivisionCallers.txt \
    84b5f3dfd48cefe93cbca88ea86073f3939de995436a92dfc24e58513a58b8b0 AxiomsWordDivisionDiscard.txt \
    0c7bee73a274bd0a910a74787f59518065e764ec78bde8ede1cbb8a62ec7d0b6 AxiomsWordDivisionProjection.txt \
    5838746ff6a31c124af3269a2cf3dc73cb724a6dae853c1ad7821b5811d129b6 BoundIncrementAxioms.lean \
    1167d60228aae8557b0e155adb0eb032af7f8876a895f5ad91469e493d1f0d6f AxiomsBoundIncrement.txt \
    65aed6eddefbb87ed9acdc065b581e3e9a3a124ac6f2ddb46a2e37e8dceb3c55 ExactCombineBody.lean \
    c4003b8a5fce2e646f6333cef4cf69216bb85342141e05a32e7833de380a0c0e ExactArithmeticRadixCombine.lean \
    0d05c4c5ec5e9109aa855759853831f1b7ee7e81382a4399ed0454dc14630880 ActiveLimbMultiplyActual.lean \
    0254fe9b5d02bba337e4ad9b20442c25658de614b981fb6a8a4141384235f39c ActiveLimbMultiplyValue.lean \
    2d7fb0f9781dcb243ae9cd3ebe50ab972ef91ce50ed0dce5512ec1ea304b9b89 ActiveLimbMultiplyOuter.lean \
    b001711de378872f247a1c72c43e6be50bb2bc2e383a0fcbdf3f169a958b51b4 ExactArithmeticActiveMultiply.lean \
    bf5aac4fae1b6747a09a821e222c550867dd233615fb6c622bee7f05287b2252 ExactArithmeticFromWords.lean \
    ae0d0de31e068d9aacd1aa34fab4e4df62da6a621ed74ee69dba5b7f929d6d27 ExactArithmeticStd.lean \
    025c818ed282d9a6be5ff65c20650389a0c931ff505bd0fb02409029efe4a2d1 MutableSliceZip.lean \
    caa089cd150b68c17d20a82def884555d4267ffc61da8ec8f1808fa312ff946d repair-exact-arithmetic.py \
    6a0181bcf16bcd33ca0b040c76b6ed8540770ac20ef2d4d392224c8a68050ea6 FixedDecimalQuantizationProof.lean \
    6826a467426934838d5612b324011fed0300c61e0098bb7ac006f4aff4aede82 LimbOperation.lean \
    bfa3c14545779b0c22458693466acef10515ce770eb95e6eeaf61ffeac50e4de AxiomsLimbOperation.txt \
    c2c424aa0296ba8e966f62599fed9a1aa0b1931bcc4992b5b313f6fd3715ddc6 link-limb-operation.py \
    562db272fbeda28e2e96f9c452875ffab3689c3d1c8a410616937c48d5a4dac8 normalize_try_from.py \
    481a76b2e592010c5d6db15dd074d5827d24af351eed6075ac3287a7ac04e4e3 prepare-try-from-payload.py \
    3da526fdcd820b75b78e8cc10662a5ecc3936f9721b9848cda53603705c7470f TryFromPayload.lean.in \
    6400a6cc51774a4f0cb61324c294d907bde94474c0ec3b41443d35f4eaca5c84 AxiomsTryFromPayload.txt \
    57699b5b0c7417d3f5579f960ab8771541dab955f229fc344bcebdc06045b51b AxiomsExactProofTryFromPayload.txt \
    794d6167fdfc5ce10afd991a525d0108f2112a103289352416b02c8d345615ca AxiomsIndexLinearTryFromPayload.txt \
    266f08d0a15b4e4d900d1290b80a7a478dd871efc777d6340e85922ceb195309 AxiomsExactArithmeticFromWords.txt \
    709f9b48f957bfc6610a666efbf381528f6ec787dd32a94a703d1d867a8c525e AxiomsExactArithmeticProbe.txt \
    0adb2572b24e77d4f8fb979bf14121f070178fc477e16504b1f8edb4ab6ef463 AxiomsExactDecimalArithmeticProof.txt \
    7231cc0be9cd60ef71f650cccb9ec891b757d7f9215a2bd1d7a003521029be9f check-statement-exports.py \
    20051ef974c8040372bbbf081efc9d344b978d114fe1be4d5e946fe572c45c1c extracted/ExactArithmeticProbe.lean \
    56b8571c30dd551414554563b029bf66d6726b8061eaca45e8959c6b12b9a01c ExactDecimalArithmeticSpec.lean \
    e61e21dba0ef066aae276a1428fadadd3e7008aeaeb2fb7228aa33966b2f31ea SeparatedSumBandSpec.lean \
    b330527f2e4d65a43973b7b7ecc868b0e342d46b9d550b090ca9f4397e7ef494 SeparatedSumBandAxioms.lean \
    65d2b93739d0523d7832368ecf26623b5e471befe6fe25184a93b3763554cd13 SeparatedSumBandDecision.lean \
    dcc0f3da3a7fed55f58b76d27cdb44977dec1fe48a0e5e1f89a48492bf6451df SeparatedSumBandDominance.lean \
    c756d83205ec7b12ff7ccc54ad3c7fcff608415b15e570160891a1b6228b939d SeparatedSumBandStorage.lean \
    e2649c11c252fa04a645e8278bf868bd5b2a1c3a6fdcd5d336ac2bc2739df04d SeparatedSumBandChecks.lean \
    556b9206a2626308e129e3f609443898efd70638adcd39243886c5fb7019bef7 SeparatedSumBandProof.lean \
    8a1d85c8d09519a8ea2ea658bed9357505ac9f17f3dbe23e25d4a50185454449 ExactArithmeticProbeAxioms.lean \
    5809844c499bd2f3c972b706df62c4ff68ac380150d45ec0772c39640b86fa83 ExactDecimalArithmeticSpecIndependent.lean \
    151cb641da24fb56a19d4dac7fda847a60542df29fa586d4cfbc818e742b76e2 ExactDecimalArithmeticSpecEquivalence.lean \
    9f74b6ba75af20fbce55e067deacba52c56e0e5053dfa0a164c8587408623a88 ExactDecimalArithmeticSpecEquivalenceAxioms.lean \
    3d6ae1d8c0d2b53fe1d2b63ce67c24db06d1b1dcab5f70d980f3ec37d1adc31c ExactDecimalArithmeticChecks.lean \
    c517a07fa906d811f8861ea55e6351d73871874056a0acdc8ce5eb23dc50306f ExactDecimalArithmeticCanonical.lean \
    88bc91a015c768a5c0a4d8c5677af3f7dfbb32eec82d8cd64f7640337e7f10b3 DecimalPadding.lean \
    c6964ed08f147bf486f5560c5f28e546549647cbe2dc06b85ce936429639fe9c ExactDecimalArithmeticPremises.lean \
    c1c6b4d9928fbf6e151bf9a1a56b654f5a29c8d32db85e6d0b3288f92c76982e ExactDecimalArithmeticFinalStatementTypes.lean \
    c6df4a40bb8afef2a33f6cda221b4f3c7e3626ff05fca568f03ad7f7f3437b55 ExactDecimalArithmeticGap.lean \
    098df6af5de858bcf9048061c91690df547ac0a4a9d8c5c96928b5386cbae8f7 ExactDecimalArithmeticWords.lean \
    222af9d206514f9eea4fd63f306db7ec733cf9b215c75d714b778b94a6a25111 ExactDecimalArithmeticCarry.lean \
    2b3eaee945e986bc5822dfab3e44c596848ec4858c9aca58dfc970aed3707fff ExactDecimalArithmeticAlignment.lean \
    369feae8879d155dd561bd7a845b8f1d48f7d0b76cd0bdbcd79d688c2ac52e55 ExactDecimalArithmeticWordOperations.lean \
    3e0b6577cca511dba562ae3b20aa21ddda134efddad79db0b7d2a2caa3594424 ExactDecimalArithmeticArithmetic.lean \
    d2ac2631ff199c498ef0cf72b1d8136655d1800d3283afdba7d734286f3bbabf ExactDecimalArithmeticAlignedSum.lean \
    c5294fe593eaaddb95109cc0834d35fe423a2989724c533eb9062e68e4c40489 ExactDecimalArithmeticSmallGap.lean \
    17c667b92d3bb8974639c92fed3114fc2cc39ca30ad56bee6fdf2e707b2064ed ExactDecimalArithmeticNonzeroSum.lean \
    c4c54b86f6a4b6514d77f1eedcee4b3e14f91ad5bbbaaa0757191663fee091ec ExactDecimalArithmeticAssembly.lean \
    8aaa8c2640c47c282d2de237d2f527a587d36d57f01aebcc94ae62a36cbad15b ExactDecimalArithmeticProof.lean \
    f075467b16c3be9ccc1df164f5ef7a5a269c54f93ccb1d840830d19bcce6c3c6 extracted/DivisionProbe.lean \
    7057dbf40eb048a866343f9d60b399b69d78972d29a66b3dc7ba84b85f75f11e TranscendentalIntervalKernelMath.lean \
    d29c15d003bde96afc98ca301c1b52e1858f5efdb0bff25709125fd50d620e4c TranscendentalIntervalKernelSpec.lean \
    d92bc42e13fd4da42a148be3505f33177bdb7b79d3c6a3b803a0355977073a9a ExpLogScalarKernels.lean \
    9e901a5b9cf0228529d4a7bd3de4f27e83e01bdf4bad62245a1200d91ca323f4 ExpLogScalarPremiseModel.lean \
    af718bba70cabe0115eaea696a2f04ebb40fae592ee39ed5077b2ad6a4faa9c0 AxiomsExpLogScalarPremiseModel.txt \
    e8ad8e70277eb0bc909a73c107918d7a08c9aa4d68f5e877764d4ac2ed6d09c7 ExpLogLimbMultiplication.lean \
    72fc50fe8ea29e9a44d87d84167000f581afcf9a03e6c32e926228bbfc3e4056 EqualWidthFromWords.lean \
    8a4bb276531f00ce4cb4afdb318c9a47eb4caae084e6ae47eb760a58dc55ba0b TranscendentalIntervalKernelWidth.lean \
    c7328eedd7f9b3fd688ae6c3c505f6e5925af83ecc4e228fe035d2532b4e216c TranscendentalIntervalKernelTicks.lean \
    11303afe5ea79de82aaef2122ce377f3968083d432f56908686edb4a28aa39ed TranscendentalIntervalKernelCore.lean \
    e5b54a2adbbafb7e19b798452a68a24d05425479ef51eed0fae6a7a22ed745f0 TranscendentalIntervalKernelPipe.lean \
    59dc543b5f841e17014e5e502a6ae9a7c49d0a887150c64f702fd988954be6ba TranscendentalIntervalGuard.lean \
    974095d7756fde6ee36edf85284c8664a195d18d04146af9c2370034a42152d3 TranscendentalIntervalKernelFinal.lean \
    b5b98d739b3cc3c7e7cbb9a2970a98348097d44581357662f26ec0f6a940216d LogIntervalKernelMath.lean \
    c878ae2ec01c863e7c5ea030ef6d89a286d2ad3b4f90a2a1a82548a741f90a2c LogIntervalKernelPipe.lean \
    394326db98580cd2a076f1dc234193e19bf07c5b1c651d2df13af07af9e1fbdc LogIntervalKernelSpec.lean \
    0dc8b93f731402fd0b1c37a285bed946fbdc39309a8f58c00d282f422d18231f LogIntervalKernelFinal.lean \
    02f82ae5d5e1ca582004f54cb5a6a95f845bb3dce6f85ea9210b77419bcb0d91 TranscendentalIntervalKernelReduce.lean \
    453eaed40473a482d66bd99d744afc9549fa6c415ced386c9e6534a2c183187f TranscendentalIntervalKernelExp.lean \
    a62e9c3bbe2d6f4353470029e8371358b4ef37057e8d87f99b77706662cd1ad8 TranscendentalIntervalBasic.lean \
    ffe084b17eab8fe5d5ff041b6d8893c2256a651c3227c04c5ce0c1992b1ae616 TranscendentalIntervalScale.lean \
    0321f3b0c7eac2c037cc2c84ad0ec2e7a135a502dfee82f06b97f8ab0c0c23f2 TranscendentalIntervalDivideLoop.lean \
    aadc3d84439e4d496788b2a90521b54ef6d6c9826ae27c3b63425ed8288c0d6c TranscendentalIntervalDivide.lean \
    6be1bfc38b86d29f9d3bee00d0c9db9a40d7cc49300b7ce4c00611634c6dba0d TranscendentalIntervalDivideWords.lean \
    8e4ddd2a9f9ba179f23c585f2a72a9d0ebfe25b50be8cf91c0938fe0ddda85e8 TranscendentalIntervalRound.lean \
    c45ae75dc02a12ce31e44618a0642370308968816ba571d386fcfc93d76b98b7 TranscendentalIntervalRoundCases.lean \
    0339b4534387e32365ff8a2d430977bd29e6c44eea38e57526da3608dc3159ca TranscendentalIntervalTimes.lean \
    64975becdc5955431a12d56e9fdc4c72ea00b37d01a159acf211d511dd05033f TranscendentalIntervalKernelAssemble.lean \
    b158586a4a7a7dfe09b4602c1b78044233b2dc687681af833c2c010774ca3bc5 LogIntervalKernelAssemble.lean \
    6d1bc7cc79d4c7ef4d5f898beb16134f4b74e61f521787911bd4fbb08e72517f LogIntervalKernelRound.lean \
    8db18fe5f4e6a9e325e8dac2eff9d8cad4ab9ea46cb0680d83e70ad584e81144 TranscendentalIntervalKernelBoundary.lean \
    af1bbb3188174e39ce8f1e3df3eb6d3410ee014516d68f3e56e4bd8b03a14d1a LogIntervalKernelSeries.lean \
    1cb340ca3a187f6dbe87bae4b9b46717ccb2fa8714db44a4fb4598440d68797c LogIntervalKernelLoop.lean \
    ed6c178f91a0c362f6caa73830c68a58fb9ecfdd6045e7a076eaecdfd3c5b2de DecimalTrailingZeros.lean \
    bc7af7dffaf623bca118ce314d81e00681eec76d25a564584ed24d37626f5081 AxiomsDecimalTrailingZeros.txt \
    00cbc499bad6765cc699684c644b93aa7023a314d790a8648ab265c2f7fd865c port-domain-digit-count.py \
    dcc0c401e8c994f8ff7e10b910644ee062708dcbc4725844a827fc91c9757030 DecimalClassificationProved.lean \
    751fc6573d843dd02a13436014b26fd333bfbc919fae417ca68fe90640dbb580 DigitStorage.lean \
    0a77ccdd406c33a1a6ef26ead1c9fbdf411b69d7f5740ae453dcb16255de3a3c AxiomsDigitStorage.txt \
    8bdf32198f66f6c05ba8f6ad0ff8266e7fd6a29e50240de7ef665fe95c1c784e CoreNormalization.lean \
    a077ef1b8a5a96bb70e5b85cd020803d70f2043400662d93ef9038003ae3a44d CorePadding.lean \
    0fee7df68fd0c50daf82b218c98b59d4013c972fa1ea006c0789196b52f60375 AxiomsCoreNormalization.txt \
    5f633074f2afdd05a7e03d05ee09c2a710d9dc269f9c0657ccee6a802ff82203 BoundaryDigits.lean \
    e4fdd7d9adc04a94ecd1fae605fe489982f742772069682a13baf9f3ca4fe622 AxiomsBoundaryDigits.txt \
    2f8c83e241add2795ab5e3dd2e2f312c3124a1e6c16c846e1ecd6c36ae0dba24 AxiomsCoreCombineMultiply.txt \
    a4880768014047f7b2f55e63fe9d27cb1e78df71c98db1c5b43eea3354f5e267 AxiomsDecimalClassificationProved.txt \
    380998dfd941ef25f1affce714367aad0d1e51d428d64fb260a74ddbe2e22797 ExpLogKernelDigitCount.lean \
    6d2eb3e6e4645bdb50339de82803adbc8c29a6fff7887bf28c7b17b16fe9602e AxiomsExpLogKernelDigitCount.txt \
    99972b7e60380dcca5ef84c4adbdc8be7987539b31dde8c773a2d9448159ee1c TranscendentalIntervalKernelModel.lean \
    5e1a798e66f9d317d81c96514fbb13ee14cd49e6b48ae9a14b66c25f9e1aa003 extracted/MeanQuotientCalculate.lean \
    3fd46043ce69081a3030e96af37171b8c11f375adcf20c7c0a48feeaea77a39d extracted/NonZeroConstruction.lean \
    4630ce8462a5b3c483b23b43008c3a16990be7f7f9896f09311d42b9bc8c8d85 extracted/SampleRatioProbe.lean \
    13bfef89ece7392249573940a497195205dc0b9ad7e6b9e50361103e11c57438 SampleRatioProbeAxioms.lean \
    b94a43a81b2a3081147bff2f988d6eadcb6ea2474125c5d09b7f8e057fb98fab AxiomsSampleRatioProbe.txt \
    854122d9be96e9eaa039fe23926ef0010f36353cb8b6754ba490ed74b532b391 link-sample-ratio.py \
    79fbce0421107851df1552c6c9488af17f42baa85d190b1d90c8c8351e181c95 MeanQuotientRunSpec.lean \
    529a6c2e42a2e0e4c305cf7de6824e0c1dd8d38ff4a3f9935253391e925892a4 MeanQuotientRunBase.lean \
    401ebcadf5c25ac07748df17e34bfaf9f20134b19042f160161aa0f8fc0bab61 MeanQuotientRunTail.lean \
    279db6970454796abb1fe19794d46dc772c06098b419dba26bfa4c78214296a6 MeanQuotientRunLimits.lean \
    e1c7dbf91b45b57a377eb11df20535f2641ca375deb169fac58cf0d6e38204c9 MeanQuotientRunLoop.lean \
    e11e41f542e350b789c60266cb9dd9fcf0423439bf10e8dc5b964adf1b8135d4 MeanQuotientRunShape.lean \
    619942d18ff8b8a83e01e21e0453d322bcbb7b83bdc38402d7c92352f384987a MeanQuotientRunProof.lean \
    691a31c7102305a4282976d4cfa2426c558258ddd6d217625e8f3f4886ba422b MeanQuotientRunModel.lean \
    ac3de29d311ceac99b4c6e75af6f1391cabeb427be31984226b38daa6866b13b link-mean-calculate.py \
    7e5da435f6e773bd494db6e5932d2c6ede3f5e166aa5ffaabb02fe57c9632c28 RoundedIntervalStore.lean \
    8e90d5ee644990e4bd333303efec5d8146fdd4a9b4b0a3a4b94ac79baae61394 RoundedIntervalValue.lean \
    88b286623e5dbf453c8f451b45665fce353aeac0c963705d00472f96081aeec8 ExpLogKernelInputs.lean \
    2bc4140f7a276efbaa46ba9944b3118873c9ecd2b87b1c80364ead7bc2264e83 ExpZero.lean \
    2543b6c3c94d3a583a40df444290ff897212b7e27af140991ad102886de2a551 ExpLogExactness.lean \
    b72433a8068f74a0ae3f37b75c9f605eab34a638cc606191ea7aa578a3747b6f ExpLogKernelPremises.lean \
    f9899d77d4f3aa7d661246b86fe103b2e4da65a297bc6038a25d2861fb9194d1 ExpLogKernelDischargedPremises.lean \
    c6878f7594bf323333f78cd84f1cab42e4ea7a4798d471120efbb6a79f18c8ae ExpLogKernelPremiseModel.lean \
    e9ff0970a627d9b0a880eb60fbdb962b19cd4e2eb7cd275a35617399e4cfddc2 ExpLogScalarPremises.lean \
    e8e22a1e36a4a3aeee7bdc02fe68b5ac20144cfabe67ac0685357ea25b65381a ExpLogAccuracySpec.lean \
    2d854cb21fc1609363012c0548f58de9fc77f0b63af2281d6534e62e459044c8 ExpLogRationalIrrationality.lean \
    60f10d63f373bab2e0232afa49a7be852d85be344bbdc592f53521682161c4de ExpLogAccuracyProof.lean \
    72535370b305eb3f11351eaf2ee4707c172746adc69cee99a89b54fccc6afdaa ExpLogRepresentationIndependence.lean \
    533e4666c3a54f621eec9ed6ed3d214bb88365766ca0606f74c51a50a842d28c LogSeriesBoundsSpec.lean \
    bf975b54469dc66ff7357079f0a04ed6f4fa72e4db36efc11ad76831522319c7 LogSeriesBoundsAxioms.lean \
    027fda24dfb3dbb0d780da353736b5f725ecf41da6510eb0edae309a15eab913 LogSeriesBoundsArithmetic.lean \
    2640f493c80e82ded7e00d0a8587c7d92ba0e3ac15c0b051236b2dd24a255e25 LogSeriesBoundsLimits.lean \
    261e8528cde88025a8d821e32c8e0a2f201d98afd32eebabb62fd1ec9e657402 LogSeriesBoundsGrid.lean \
    2d2aaef164f256fc714ded923989e11d63e4d354cd12f98ab666aa6a68b244e0 LogSeriesBoundsBuilder.lean \
    a51189004e3e054ba3de683d6845d01fb7b487210b76fb794dd26c9292d07c71 LogSeriesBoundsSeries.lean \
    8ff9e043714a0558f4674c2b3842ed7e650cf0ce260c95539aad3fbda6591047 TranscendentalInputSpec.lean \
    1c8a341b7ba72a4df2437ee371cdb1e63f5f062365d59883903afc1b4bae0d67 TranscendentalInputCopy.lean \
    1c8550ec8c53ef813b9e997a0c354ac8af2774fbcef7d96b4cd66b8badf52d4b AggregateDigitStreamSpec.lean \
    1324eda83e67516fb26abccb87e02a717edc6290a6dbbf7a5ec22183432a1eba AggregateDigitStreamAxioms.lean \
    c78a8e7bc39f1089bc5d1df10682ba24822461e7776394c276f4d271125490a5 AggregateDigitStreamDigit.lean \
    2032b1b6271d7d5c2cae6e4a4a7949d6f0e5aed3e3eb1e51da134a8d919c207a AggregateDigitStreamAppend.lean \
    7d783ce1f49a0d722a833c4182e380424a57823232af80aec068e89d75259c26 AggregateDigitStreamOverflow.lean \
    143c2e2dfc5f6d52e0991b0f51f56f0f13862025b13871d9d907f5104861c047 AggregateDigitStreamChecks.lean \
    717bc5d265e55d11930987dea3c556d71845905d15f1ef4c964dcf1ea62211c1 AggregateDigitStreamProof.lean \
    1b9b63ed36c095c8f92810c6a5199ba793f2eae75ce6dc44759c5f322692a83a AggregateDecimalDownshiftSpec.lean \
    fe7bfcb0eb4adb6b74710fe765e4de0838ca4083a62c39cf9c5dc5ca05645cee AggregateDecimalDownshiftPremises.lean \
    8cbd2b249e19028f896ac4756a46f6c9af8807a1afff4176ecf913c93cbaacc9 AggregateDecimalDownshiftPrefix.lean \
    40d0b37b428def8bcc1a54ae2b2ae86c2b13be30795f499d61037e78211df697 AggregateDecimalDownshiftTail.lean \
    20fa6a207465af3cf089d205b3863c0c4e5c6323d56bcdcf2891b8c9fd58acdf AggregateDecimalDownshiftRemainder.lean \
    35f80f481497c6b25b3961d988d44b04791b3eae00139d514e8dd6c5c7820db0 AggregateDecimalDownshiftMid.lean \
    e984cfe03713d5974f0c3cfce039c571746bdd208863d253f83cf2703f815183 AggregateDecimalDownshiftRound.lean \
    dcb547c15718e4d9d0583383b151e5ed3b3701de019d1e717287e6275b5ba8c3 AggregateDecimalDownshiftChoice.lean \
    5f79d8db0894ffee79fa4908759a4564871b4acfa1e87b774547a8063f715b01 AggregateDecimalDownshiftDiscard.lean \
    39a6fa8b86669930672eea5222472c525b6ee95b439a5fb3293dcf2cc971dc97 AggregateDecimalDownshiftProof.lean \
    e0a7d1b1ffc8c431600bcafc9b56c77b9487fead5c084575846d60d299ab6284 AggregateDecimalExpansionSpec.lean \
    4de778ec3d8ed712eb9f448e2f7614ce6ec46b4f1a9980914257b0519b83a0e3 AggregateDecimalExpansionExpand.lean \
    85c3208f5bfac0084fd0815e85938db512a49fe611458e8185151aaf2f6d478f AggregateDecimalExpansionStop.lean \
    b7df1549e56a932e586304c8b54e235f398e2f348b0a7717cdac7dbca8303c1e AggregateDecimalExpansionChoice.lean \
    86098c34bcdc29f307aa0a2ff06536f4b1cf15d62e29c957ff5db7f2e2790627 AggregateDecimalExpansionCarry.lean \
    61d1b1166578f056aa3c025ab754eb019592c8ecd4e638bccece6f472d754e43 AggregateDecimalExpansionReject.lean \
    3d51a20a50a6d4eea77e7d855ce78ebf3affb919e16f8e9b6defe5bfb59594f7 AggregateDecimalExpansionJoin.lean \
    f96dfad0d3785250d3b4d8fdaab3e2a49363c989980d45e4f7183b46750fe08f AggregateDecimalExpansionProof.lean \
    c5a6c2918fbe3727aa19404786fb3edd8d8ab19efba4aef5a266a352bb1923c1 SquareRootMidpointSpec.lean \
    e1c4f11a353f9df22c0029f8dd5efd88aeedad5b2907cfc3c90335f604559f94 SquareRootMidpointReady.lean \
    21d4ecffa715d58a739e72c1a88898737c8a6475bdea4d08cb54c1070e4c96b2 SquareRootMidpointDirect.lean \
    38de5ade34065ee39ba88fbe79c314c781dbb53ae722cc596a433918e8a21817 SquareRootMidpointChoice.lean \
    9264db1c7798202acdbfe937aa564004599785a16b2d604a986f9db6f5a0b817 SquareRootMidpointRestoreJoin.lean \
    bbb7a21efed714731735d0ff368106182cc45c1598e8c6f19ee9d23345831afa SquareRootMidpointJoin.lean \
    f57cd0a622d280c557fbbf4abf58e688c6d22a5ac3aaadf1e432c5e5e8111716 SquareRootMidpointProof.lean \
    318b20240e366659acb656e54bd33fec866bd443e682dac634315214bb24bea2 SquareRootStorageDecisionSpec.lean \
    700c6aaccd614609385dab7d45e08e37d5f36b77eb2b20b18a0111de558bb343 SquareRootStorageDecisionGeometry.lean \
    24f4e57307685339f0b045007d968f06b79b5213f34963458ca2a54140008887 SquareRootStorageDecisionRounding.lean \
    db101320ff61332f4dc129a6c97f934d9c56dd2167831ea602df21fbac9ab0f3 SquareRootStorageDecisionStorage.lean \
    a9366fd37bef14d8eb1ef5beb0ea67c5c6d7b8a0ac370e9fdbf4bf70b0fceb76 SquareRootStorageDecisionPremises.lean \
    ffb758b4459c5ee3e418277cbca804affafa589725609f8cf2567817097aa116 SquareRootStorageDecisionJoin.lean \
    e85563ec99278cd922a1c74fc45c08c77d7eb37214962bc00df669dfd06b5081 SquareRootStorageDecisionProof.lean \
    8124e1eeffbae9a686075eb6d11fd5b2d74048d852e8bc61573b49682f3a8d3b ScaledRadicandSpec.lean \
    215c5424ff06c097abd35b9a5567facb16d173ee689f93832e891366717a1195 ScaledRadicandCut.lean \
    4e04cbd5fbf8e4136bc86f21ac4d2ec92257c18524416de7b77e402d812ff5bd ScaledRadicandDivision.lean \
    ef28d8c24ebd7e9bb9bb49afce24c0104b837a68b0c639aec1de7abcac3450fa ScaledRadicandDigits.lean \
    8a27f2ce783cf42c74501af4b35efafe70be9bbed283eff5cff28bc6688979e0 ScaledRadicandScale.lean \
    b3eef229e49d7a8845df44e774369608cbdb5b2fce52a69c53614cad1d61f6ed ScaledRadicandLayout.lean \
    a5b8a93fd416fd24d7fab8f3e4105a646a6bd041492abf658978dbd5585b648c ScaledRadicandDomain.lean \
    c8f0131f63349ec54e66e6c802d5c2cdc8aa35ef7218095f6434fc2f5b35a98f ScaledRadicandJoin.lean \
    75d0db0c8b523db65ff27deacc8a63b4890c423df20a26c6ff393e01a097584c ScaledRadicandProof.lean \
    51461a19678f350944e88b4145548734c72e66703eda2465ab6d9da82356ef6f MeanQuotientSpec.lean \
    08da6fbbc99f4e02c668fab2e3f67c5bf51b215dcd6dcbba45be32c907884e5e MeanQuotientStart.lean \
    7b73464c813a5c1239551ee9d11b089cffd21903c27bd6d7a615e3cf25f862bd MeanQuotientValue.lean \
    f507b66f282e43754bc444cf37ddb72c8a655565be924c176c88925cf8edfd51 MeanQuotientSpace.lean \
    caaf5c6d4a504d9e90650a656c952b4ce7e6d501a43c9db83efbb15b1038db48 MeanQuotientDown.lean \
    844736c85b19d6c2779a520bfd6ecf72ce0ecb93c5188686f6f0945af80bc084 MeanQuotientUp.lean \
    d7941866ad2144ad9a551880e4f4a35d4b9054cd5c612514adcb24c31b11d3c1 MeanQuotientRefusal.lean \
    d3e19bac5156aa4bdb53dce0b7bed09bba79d20a69484b0051e3633596046a92 MeanQuotientJoin.lean \
    236b1b7f4700b8246f2b8af80df0a6e2a6bff09e819a838e218f284e4dd369d8 MeanQuotientProof.lean \
    f2e560dc307e052e594e4a39bd306f33483ace94bb20040e65e1be2dd9664862 SampleVarianceMomentSpec.lean \
    cef23cdc26101031ebc79618df630b47eee60803b2d3d2adbbc4e9613678ec8e SampleVarianceMomentPlan.lean \
    29f27a7b707a12b62ac11dcd1844786b4e09eb60d9bfb581d235549e6da9eb10 SampleVarianceMomentMeasure.lean \
    557faab04e8de9f233e0e9f524615d802324fa9673fde7dfd769fca3ac104e70 SampleVarianceMomentRow.lean \
    c8d6e862ed4b39af7dc58ed876496ba185aed2cdba6ab056e9f98bf9e8bf79d2 SampleVarianceMomentProfile.lean \
    29ee88f8027d920a6064949fd526c957d98d52f039bcfd450c701a21fee80dc6 SampleVarianceMomentPairs.lean \
    cdea269505bfc9e5f51a8a82415a62760b5ba42f2966d7e63b0352b7e8f21c1c SampleVarianceMomentFold.lean \
    9ba4a085dfc9b4641e12486726350a2b3a2751246dc21d38008d734a0739f6a6 SampleVarianceMomentExact.lean \
    f157ce30e7226a62e9f505e2d7e0e52ba62327ee785c7a9365800caaf78bc9f3 SampleVarianceMomentBounds.lean \
    7f1384ba3807ebebf1dfbf44cc6d7a910c43c60c9f7191e84c08680873c635fb SampleVarianceMomentEncoding.lean \
    384ca974c5f556f1db0d964636c86b1425f35efb5a3781a40871306783414472 SampleVarianceMomentReady.lean \
    a49a32d696d5714dc3b4a030c13e56ac12ae8e25ec744c071162b49afe748579 SampleVarianceMomentJoin.lean \
    783a446512ff93fb0936de84b126b632fa4aaaf8a287e8d733a0995e213b5302 SampleVarianceMomentProof.lean \
    71f98457bf37f36e560bc9b72c14a82babd0329a64a6c21188f445f656458191 RestoringSquareRootSpec.lean \
    d0e0482bc72ccc19537cc90d718034184334dbb4a3b0933f49a91a18375e4535 RestoringSquareRootAxioms.lean \
    b2cd10d0a56fc1e3b7e1338808b28d832344ac9912684d8efc378fdac848c023 ProductDecimalFactorsSpec.lean \
    e3496cd9cc8bdd66c0cfcda7e20772d07e2a16828f9c3234555b03f360f814bf ProductDecimalFactorsAxioms.lean \
    874c2336fea4496d2b59b55eee597bd1235ef0ae45801d694dffef70fe015670 DivisionSpec.lean \
    0893e8d01db9073431aac4a99cf0539f1841ca84ab84cb9cf4d65b3bddbba0d7 ProductDecimalFactorsArithmetic.lean \
    877704079194c06db0b781437a86428f31bc6ee3d46ca74c23ccc8867f343cc5 ProductDecimalFactorsRows.lean \
    e5f2652cffcca9a845aef1bfe00ef9a1d6f720bdcdcc5e07dd69673cabc494bf ProductDecimalFactorsChecks.lean \
    92dccdf4d7444968aa2662473f132c766eeca67afdd69010f61696663f1720fb ProductDecimalFactorsSplit.lean \
    05509f27400cf128d2c449b54952a446eff60d90d2b3621996c592edad7530b7 ProductDecimalFactorsProof.lean \
    27bf7d9d1f28ff45c8e55594d6c2c036438d7a2fdf287a10be7b96d7cdaddc61 SumDecimalAlignmentSpec.lean \
    ac4dcb0dba9831e27f05b2c09473843b8ad9154d9c7fa2cf3538cdf0802d4e4c SumDecimalAlignmentShift.lean \
    844626972bb14986109455eca85fd2269693b47c144132df41988cb732bf7e31 SumDecimalAlignmentPremises.lean \
    968afbe0b54e00850d6a2c80fe6da83ebb758e1b49d4b1983057ce6b61a83c06 SumDecimalAlignmentStep.lean \
    3443a5985ddbd981f8058704c47240c4bfba852e09ea37414b77b5c28bf9839e SumDecimalAlignmentInto.lean \
    43608d7a4f0002fd6da7a1af20e909be1e00e34fb39d88f0dc6ba1b27b9ef76b SumDecimalAlignmentLoop.lean \
    df7555673f0be66fc373a28b81324e2ec265db0303ce55a00ba43e858a059de6 SumDecimalAlignmentProof.lean \
    34d59463d621d26e20525cd58c26da9901fe766c594bc04fb19af14cd9846c4a SignedSumAccumulatorSpec.lean \
    2eff24f15785c7d337706b3bcf5e9840f84cdf3664d05ae5fae465e43cc862ef SignedSumAccumulatorLex.lean \
    cdd710b86c3584daa019394b0e8846750993987ef255f1daa430cb8726d9350b SignedSumAccumulatorOrder.lean \
    4a86078e562456b36e3172be29239ac9c4e5c8fc8272de356a62332f7d01d00f SignedSumAccumulatorAdd.lean \
    896c23db25af8d032bb0136353c97e31fc86685d65c9d74c6551accbaafaa309 SignedSumAccumulatorPremises.lean \
    e5a43ff07cbc6ad058a6b80b47dc6293eaac2687a93ca0661907a424ab0447b1 SignedSumAccumulatorCompose.lean \
    1726ff9f418ef0461255e58b52b6c8916f2af342d8c4a001802751e1b7ef9393 SignedSumAccumulatorProof.lean \
    412e062b2feaa51107b5eed90aef176e33eab67d53222d29c607362b73a01216 SumBandFoldSpec.lean \
    df968c97b151803cb305b583390a7e7d6ad348734bc9e5d3de44ff68f19cdac1 SumBandFoldBorrow.lean \
    e688b9f8f1b21bdf4ab1330149f31cc08d3601d1f93b91b3e6a567361b9720ea SumBandFoldPlan.lean \
    0e3b2a8f09daaf1d78115989823be422580af69f48f7cac1e4ac916271423d9c SumBandFoldSize.lean \
    acac527ef6c1fcf9b5017a141ae5d4b846ad16b987618a2d71a6d7659ec4c167 SumBandFoldGrowth.lean \
    efdf56bf210f3176ca046df4f6c762557a0f057252a5f89659e036dddbd51853 SumBandFoldMerge.lean \
    b28b9c45b7cb25871bb70cad09419c0e35f3c3c930bb13b5257060b4c1222223 SumBandFoldProgress.lean \
    7081e8815d397e94c5da74866e1aae913f2016ba4aaa2f48ed3ae183fb01341d SumBandFoldChain.lean \
    5c40fe1bdaad1af9795b02acc68b71efa2f1f44941d73fd8cc69e40ab90926ca SumBandFoldFinish.lean \
    572d4d11d88aaa5b6dd1e46cd2f8291c2104f2b54466889827cff6e53c9f06ac SumBandFoldJoin.lean \
    d537010bc4d8fd592bc6669ddab4d4dad78a4a15354a5bc24435d2c4ff6316a4 SumBandFoldProof.lean \
    adfb823a5324f00e87ca47fa849f168c948dcbfe2db1a40b8288943dd7864abf extracted/FoldBandProbe.lean \
    3cba897ffd70288c9ffd550b083b4903ae46eca7684e29b876982d6385765c18 link-fold-band.py \
    990de0720198ee21f28deb40e2ea6beb2532844f8c7eb031fefceb52b6102243 BandFolding.lean \
    50516e116ac8c87f7f8c1a1a3c81c705ba2a88e73cae3c3b1a10ac5c74f0a7f4 BandMerge.lean \
    d5ef9c005c404a83639c191ff5f90bb029a3255a90397f3ab22acddab7f73ffa AxiomsBandMerge.txt \
    13fd5bdea2dc4206a3b2d6a16346a626fc99f3e7db002f8a3d85a611f4858ebb prepare-band-length.py \
    06f5ef650c3c07f0c569d28f6c3907d143baf4957715495a54ce5e8dcd98e57d link-band-split.py \
    4f137581d21455c8df85f83ff50353d695e5241610116a1ad9342860b9222c8a BandIterator.lean \
    b57f95a3b0da389e1095db3433b09329a1cfd9e1f2eca95e373489086b520721 extracted/BandSplitProbe.lean \
    656b7e0bb4b0dfa1f17ffc6fb34117207479441c388ba391b02c306a7c1fad2d BandGrouping.lean \
    d4f03969787cefd253b65c8cf20c5496b6d86c69544a9481adffb165b30137e6 BandGuard.lean \
    fca8dfec9721395b9798249772852c482f0c0dd16ed15cf253de6dd560b5f33e BandWalk.lean \
    d9093cfb83193413823005eced283ca475c0c2a4e5a595e3a20ab69b3bfd4cb5 BandSurvivors.lean \
    6b008581a832f5b58d4732d1e1dd31adad2785dd22b0cc51d906fb3c7951977c BandFinish.lean \
    ee99030b4f8d2532de10fdbc6034f540ec1b0891620277c2d0e2be588d72e8e4 ExactSum.lean \
    3c2faf71773d3c22b9e68afffce7c5b2039893f93e3a614305ae5113ab1d45a8 AxiomsExactSum.txt \
    988fb83c36ee7392c7cfcdd779961b7e07027e92533670a25a6becf24ee863bd ExpandedSum.lean \
    b6bf0fb94309f35eab17b77c3b0bf7d2af79afa791e5b1285343461906f26ee6 ExpandedOutput.lean \
    7bced8f072bdffc62135f976d809bf4a07e35a25477d71205f8aed3a0c7fdab3 NearestRoot.lean \
    e00858f7179b383a141a5be243122dabac2881b6472cd76bdd98266c2acff0ed AxiomsExpandedSum.txt \
    f0caedf721bd7934d5606748012af37e4097dab82ff37f7308578e850c434212 AxiomsExpandedOutput.txt \
    de5790d2ef9d48a1831ae9692c3b144ce94bdd15adf54c0d25d2dfdbec6cb5d1 AxiomsNearestRoot.txt \
    99769975be8939ed61cd59f419e4031e4183ec56476e2798e29a813dd76a8eec AxiomsBandFolding.txt \
    e65dc9f23617a03fb304698e4b2e0e691a9d385903920d792d5237e77b996dcb SumGroupsSpec.lean \
    b4e5e2e4e138f622a3f858428134afba64a7fe07d9b01c6ca67af735d22a0a78 SumGroupsPadding.lean \
    da8de5b7945d6304d32359ecaef92b6ef775b8388e6c5deec013a83c142adf80 SumGroupsArrange.lean \
    8cd801c4c6bcac9113eef7b820643e1fa0f4cdc68792d1879478adcbcd684a6c SumGroupsPair.lean \
    fd133f80e2c4ee3950833d28956add4f83eb46e429fc61404d054a005c05551f SumGroupsPartition.lean \
    9ce08ec5e73943dfc7bcd6f58919b0e761fc531ab40619b5ce4886575e902468 SumGroupsTrace.lean \
    04a47c6ddadbd0a11f18adc3c8ad3703d3425c14db356f37d0537aaf838328b7 SumGroupsOrigin.lean \
    a5bbc1b71cd711e408fd10a65974aeeb383aebc6b102f65d2d1ffc9ead5cbd23 SumGroupsSum.lean \
    c0d7156ee1da45f973ff41f782db09978647f042f160b7868da4be4f6fc2b443 SumGroupsSeparate.lean \
    c483359d58e6c26302e23e9ce4edb9eb0b5d3d499ea79e8d409cb853c2ef240b SumGroupsJoin.lean \
    03f7ea776c15d1eb69597e63daaf90a767421e8460ca45f67001a73df554f578 SumGroupsProof.lean \
    296da3810cd703f468f9ea497ea7b2cbcedb3455a4a6b2927d27da8394fdaa2c SumSpanRejectionSpec.lean \
    39785be0fd8c3f20930e55c1c7e9769734e245ac5903cb61b8deed691c407e49 SumSpanRejectionStorage.lean \
    a043505bf5bc5aa25f3cf80928b25260dd92293b60a4522da01ede9e3f6f3d76 SumSpanRejectionGap.lean \
    bea1fa681c75f0a37f8b12ed20deafb0a9d528dfc59d79f9b3d93978d5af7b67 SumSpanRejectionLower.lean \
    3a272713aee6cd820d335b056bdda3b68099a1d6380f1932560c86d439d65ff0 SumSpanRejectionPair.lean \
    6bf4742df4ba8cdf35679b5ef93ae12fbc02f137f7ee34615adbf0b71f72003a SumSpanRejectionSmall.lean \
    4ad89fe2c3ffc3be03370419e96b1edbeb62a551ed6e2c415817dc027267fe00 SumSpanRejectionLead.lean \
    bea196e754fdadb35944e66ae8299bf3d13c63e99779058cd7fd0bac525334df SumSpanRejectionDominance.lean \
    24822a07b95e69767a96c98fc20c661b153fceb71cb21f45fd6e2f5f236ba519 SumSpanRejectionWide.lean \
    17bb4502afb5eab77a1f659fda3b399f656dee73b35d3c68c925f3b1979a827b SumSpanRejectionJoin.lean \
    e4a112e22363b6c028e3a602259c06ab6f1deb3613d7daa18e87c6c7c91ff58f SumSpanRejectionProof.lean \
    0af5b5adcb25f3b9831501c2490d67681c1b6be7fd8404b5512ba0f5e7b0c14e SumAcrossBandsSpec.lean \
    12a6f9033c051d6a3a3fd67cda9e00bb617d907e941c2310cf860d4ddbbf67a1 SumAcrossBandsCapacity.lean \
    81fbfb784f2d5c536d9dfc8ada68c58cd896228e65b52704e466e75126c901e3 SumAcrossBandsInputs.lean \
    9452f923cc343a3934800856d3e43a1dde133e38aaabc31fadcf1be603f5dee0 SumAcrossBandsPlan.lean \
    edd928728bd8dbb8c8cf775a3e68377ba20dc21914fe18b7cbc1e230ee96707d SumAcrossBandsEdge.lean \
    aafe70b5aa33a63ac62359ae9be0e71476f5abdea69d5eb06e7ca61383c7a475 SumAcrossBandsProgress.lean \
    8512b15dc07c53eed08a3772fb7d734d816549c31cd9671647c43657b355cbfb SumAcrossBandsChain.lean \
    5369b01499c21ee1f86326133dcb47f91c0e17ba3d4881ceb67016ec7b539dcd SumAcrossBandsRun.lean \
    13625d8b5921f16690a1ef3e33ea89f68a902dc458ed5468e82c1786cb489370 SumAcrossBandsStart.lean \
    bcaee0be1ff034e8c01c0421ad1b754be94fc18bd212ddbbd2969c0b7c2bfde5 SumAcrossBandsJoin.lean \
    9044c74e0d277559829a45f1d0c835982bf0a538db708185d7781e4761d01472 SumAcrossBandsProof.lean \
    b5a9e8dd9bcd027ec971054e001a33f05152c35a6fd4ddb12821472574f84222 extracted/SumStorage.lean \
    87083ebf93e3709cd42ff6d6484b1cf463a8dd08c8be441e29fee50ed95d2b31 SumStorageContract.lean \
    c0e3e71fd855ab5cc8de1767a56e2a8bb5c6355b2d8bb9d223e0114eaff21d85 link-store-sum.py \
    832cd241e5fbf9d438645763a80c194393e62ad14e3b7d578cecfbb1af357b47 AxiomsSumStorage.txt \
    bccebfdd8b110e6993c23ff207e510497443b60271345ce9b15bcf1cc593c702 RestoringSquareRootPremises.lean \
    1b18cc783442adc13ebb5e1330fc2fbf8eba11116cdbec37572f90490a222d27 RestoringSquareRootStep.lean \
    7d9492a4e8949ada193098f81b2a8b92ddeb2da7c4301ae75c0e01ec3f8f19c4 RestoringSquareRootDigit.lean \
    b46a2c7e82107c557a25e4884a0078b9b91edef836270c39a4db5013bc39d63c RestoringSquareRootTrial.lean \
    7c51c509291fa14c8b782090741f4799b779b5499576d5607f0525eb9e90dbb3 RestoringSquareRootShift.lean \
    e54ec612ca1112ceeec6aff071a2a12ed9df3f98b872249548238979c9468e11 RestoringSquareRootChoice.lean \
    25cea754b6154d3bbef8e0d5f35b02ca970b0d1c87beeef1a8c7b0642a8c1428 RestoringSquareRootBody.lean \
    2273a6b73e2c23cae4fb313e01acce499fb6fe072a8002118faba1dab5712c01 RestoringSquareRootChecks.lean \
    8e1e32b3e98cb9562cd75fe9d0c873c6d00db992e4a6735d87845b6cb9740c2e RestoringSquareRootProof.lean \
    885a9737f5b828da5c95ba806122cadc1294c0aa09d15c93c86fa7af74bd66a4 SquareRootResultStorageSpec.lean \
    08d86ee9132eb9504dc3516968a34c67f764390ab1fe737ff455abc43adb4ad1 SquareRootResultStoragePremises.lean \
    c4da2e1ea7ce961f32b5d1f62ca83e56555c727eed0a2cbff2be00f617e8d987 SquareRootResultStorageProof.lean \
    ca5c88d4acdab61e87b733fdba68ed8561bb693b82f1317f080184c1262b52b1 RootOutcome.lean \
    307c2726f65a161989e658c67916232a05d2451775f1dee8f424c8cd3651c117 SquareRootScaleGridSpec.lean \
    21a6c995915a3e421d32cdaf102ed5a904b0df537d81a315307fa91acc17188f SquareRootScaleGridZero.lean \
    3b5a8e19c0cedf8374bad28692346311d3b08bdac0cf7668a74f33f4864a48ee SquareRootScaleGridTiny.lean \
    8f7976375e62954268b724f4bd47e8cf6dc7474e216c6479ee15fe08688c1dcd SquareRootScaleGridProof.lean \
    561b59b681a35797b8172456e592914de638961bbfb3a97ff6e23060a163f75b DivisionCorePremises.lean \
    cf6d3afedb2f9689d6ed0aef074a5b052347cd961ace72e71811660638825882 DivisionFinalStatementTypes.lean \
    3fbd2596de705c72fce2054e9c96013d1d46d555335f25c625f71f313ae77116 DivisionChecks.lean \
    a372151aa0a6edb78dc1d74795c6f873efecb8fd89e6617449c933fdcd72e8a3 DivisionWordProofs.lean \
    0825364a8807c2683b206c62dbff39c66f29e1a8703b5be36e6da9dcbec31298 DivisionNormalize.lean \
    51d68a29a449edfa49e0478592fda1c434fbb90db9f2b5bcf44c58093ff9b0f2 DivisionEntry.lean \
    18b8a228e80cfc033fb052e8d8458f0b0ff814be11c481eb75ebba0e82ab02db DivisionFactors.lean \
    958d6defab7149bcbc6d502699ed1008c1189ab02f04b96109faa47239e2f185 DivisionCarry.lean \
    c2fd7beff9368089adfb69bac11a991dd040d206a155bed32cd8baa1e4a9264b DivisionWordOperations.lean \
    2e44358c9f70545e4d1d13df3565cc8f306906e851b91e2c44c0eecb0647482b DivisionQuotientWords.lean \
    b1deb8791edb1ec1dd260e7ac778b384527fa4d8d94815a793f5bc75e786b622 DivisionLimbQuotient.lean \
    c187f2bf65e0416c38e35c9e4d91492c2209277be1d4f98d4a0554ed6c996491 DivisionWordMultiply.lean \
    a60632a7c1f4f1391fa7eb3e78b8bb2fd66e3ae6c6f2b17ff30056e5633bc515 DivisionDecimal.lean \
    8ef506ef15bdc1bd48da59a2ea60000829c2c7651b3601fde9154161058e8cb1 DivisionExactArithmetic.lean \
    6b9b6246e480f927a92e9f96e759947464306dde40ece20cd656c30b0e185ef9 DivisionIncrement.lean \
    ec39b67b703162798c72003b40922c7218a1fc622e6d5fdf80290632d89fb2f3 DivisionQuantumArithmetic.lean \
    a60307bbf7a9e842c7ac26fa8f165fa2b4ddf8e62b992bda26df811840fb83c0 DivisionFinish.lean \
    ef4fe77258d89640f89ab0954e639e7bfe36c21df1d2bf853ba58ce17586f4fe DivisionExact.lean \
    a034e103f601b850a8ecebee43a9e29193d58683a247ad04272e9789bf86f997 DivisionQuantum.lean \
    cd5bd181a5ed67520d56b9eed0466d411ff0f60ea19e2541525061f2536dbb56 DivisionDirected.lean \
    999d68e17b00cc6fa2a1c2362102d76c00ee6ae78f67fd382b3177e137e6e91c DivisionHalfEven.lean \
    8771790e3e65fd1f67ff09605f7a97752799bb572e7c997977b8eb11d6a259c0 DivisionProof.lean \
    5a9f23a9ee04759a96b815a9f589108a507a01db2dc9ad6cbb3da450da875789 DivisionProofAxioms.lean \
    06862e4af7cdd26c0229e0b03527ab8d229aa6ba18db628ff5900a08e64f0bc0 DivisionSpecIndependent.lean \
    4fe25b8d5fe67cfc29ec05a5120159999f92825ec12ae75eae14f8dcfd17a946 DivisionValueBridges.lean \
    b1d99fccbdb0754bf99d83bfc2913dbd917f2bf99a48874e63456105309a58d6 DivisionRelations.lean \
    21c95ec89d4527f31949af1c64027cf77bbdc66434b3303c6d6c62e56b3b9f53 DivisionRelationAxioms.lean \
    6bf685c3f1ed805c28e645e2a42429d579bc945d499c7b8a33c69edfc314d500 DivisionIndependentTarget.lean \
    f8c5f5758995d187f4f4530b794a969e975b574db68b4c9b69d772aaf84089ee core-world.py \
    84ea2f9187e49914b32c9544c02f692f3d682b2f7721c4e3ae627100c2b6184c BoundarySpec.lean \
    80cd34b8d3f0360d3ff0883de18137bef5b1eae30948a64ca24dbfe1625a14c8 BoundaryCommon.lean \
    fa3e8777eb819d98c978731c9eb30737c84249d56b9d4b60f507f4e320ae8a43 BoundaryCallerSpec.lean \
    f507ec34ff1039e236a50ec187248c998ce879cc06fda2f023519d6a4c59882d BoundaryCallerPremises.lean \
    14d24911bf6ad50556cfdfdc26ab6a87ba42b16391278c926ad83379829dae16 BoundaryPowerSpec.lean \
    1e3dd27444cf45423b6b70e9aeeb315d8f8ea21329179dbd95ec19cb66f17dab PowerPreparationFrame.lean \
    e428a0d37a75a6f2022b862bf4a9cee258b103de95826b473d548bbdc93e61f0 NarrowPower.lean \
    78617be9a27507066cc6c0bf06c2a887edb3b8c58206d471ee1c2811154abe7b PowerScaleWiden.lean \
    9e41e58f14023205a0d1e6776031a3a8bc350cd30bb4554d124453d69c858f9b BoundaryPowerPremises.lean \
    5a6c4b5ea6e4db1d78bd1ef7177ee896b3e0b567e1021d447cc91b2af36ba583 BoundaryPremiseModels.lean \
    dba4614a4a0df65e32758a10af27bc2f747257be976895d157c646fb6847ba5b BoundaryFinalStatementTypes.lean \
    5e5f755fe4b8afb1858d49253091912b8ef41508281660d6a28fcdec24de0d3d BoundaryArithmeticProof.lean \
    cc833ab6eba565ff922a9b627ddb3b178925cd96b74da6bb1967458f3b7dec80 BoundaryDivisionProof.lean \
    71e73061dd609c762e073971aa54a766351b16d75594b326889d958bf01a9ff5 BoundaryModuloProof.lean \
    43d47238f706bd097c337918c2f8905ae912633c50a1258843411e3df80d58ac BoundaryRoundProof.lean \
    28ae74d0b7fa4cf343b40a8eca954ddfa6ad9d91eba26b99595d300094b9477b BoundaryParityProof.lean \
    e5d608a19eba93a52fcab6c6047c2d6cac7fcd22c1f34776ef4f9b382130729c BoundaryOperatorProof.lean \
    105fca978f65ca2a6fd7b95f8d5c9ce41a6372f61f7528627a9a28dadded6354 BoundaryEndpointProof.lean \
    95c21881eec555b6a643efeabc577a28d22a169b071074b7f4cc0cb7abe0a9fc BoundaryExponentProof.lean \
    75c88c36950a698e89e674841c9a0fd3a4394ed835a4e8125541709e5c42fae6 BoundaryScaleProof.lean \
    4c4ee5651ab12cb629a3cd94ca0dd0ef8a69bddb07e2ed6c48e1b5c33b5e7703 BoundaryPowerProof.lean \
    ff18314338db2d0d480d4384598a8d9754c3b7db4822d748f8bd25891fc7bb23 BoundaryProof.lean \
    00c31dee61e56e5fbfce38a790c49278b6b2957357098caea13f9af347737e03 DivisionLimbQuotientNarrow.lean \
    8248cc481e7d4ce2f649b0bcad13d4c66bfa26531d290f24adf71139488a1301 DivisionQuantumControl.lean \
    2a4ffff14b00192cf5fe8cf22d281c3ebc65191d2cd3b97a3c838e171ed7075e DivisionQuantumPrimitiveContracts.lean \
    8f938516e3a156969e532ae2d62b552a3f0a640b22e8c7936470f1341e5a5185 DivisionQuantumModelArithmetic.lean \
    9355757d898f900eb452d41cf22a9a1065ca4e6f73df3b2a092934a55b4dba97 DivisionQuantumModelInvariant.lean \
    320e13657bf11b75a0e44f3ab4818b2b4d5136645ba97ff01a809f5fa7eb19fd DivisionQuantumModelAppend.lean \
    b12d01663da8f3a15f13fbb4a7cbb5c9eed3d6db35c757724845fb0bb6ed81af DivisionQuantumModelLoop.lean \
    8f4d57ec6739ef2c74dd5e8d940bc079d393cd935a3e9590424bd5781f4f289d DivisionQuantumModelFinish.lean \
    8c231bb36d22322b6f142945be2816fdcf1ee1a65f6ff644bc2d38e813fbbf90 DivisionQuantumNegativeShift.lean \
    bd296a07d15c2c8d619d0ac6953d708c40a4818e3ff032cdabc3c7d6e7bb1017 DivisionQuantumModelNarrow.lean \
    f720eac086ef15d50e61fcaf585ed06de05bbdfb71d78a883ce4c6a527acbf6e DivisionQuantumScalarWidth.lean \
    2fc2f7b5505ce1d10d3dff6ac9b36ec1b608ec566e1f92efa3dafd525504bc71 DivisionQuantumScalarPadding.lean \
    8d755f10686b7b08cc0218ac170df72055a1a40d0062e54db8499fee5de01771 DivisionQuantumScalarDiscard.lean \
    82cf87e5dbfccdb7181158ce1fffd641ff43abfb4db4af7fa0bd5b29bd159eb7 NormalizeInstances.lean \
    e0d7f45c46209a4f5c057a51bd477f00240dcf4b4f5ceb996e9cba231160ff32 SquareRootResultStorageTarget.lean \
    fc46da0fbf27d1f8821c78ee7f506e582056065de5560147ea16da5354815ab5 RestatementView.lean \
    2c46166028921c2e1049defe881e72b913b4318307d2c97abb7062b291baf354 NumberStorageSpec.lean \
    4c6cd09961ed17ec940353b7f9e8edf71651ce6e0b560f46dbe22a63b0ba119d NumberStorageProof.lean \
    e06659ebf8541b348416bb67085808eb9340e88ef341eb1272bb2867f94285c6 ExactDecimalRefFinalStatementTypes.lean \
    87b185650cec9e778bcfb09ab29bf71eb2899ef4851b9f71ae86154c1c925f62 WideSlotsFinalStatementTypes.lean \
    76b3afd24ab3a35ecb933de2cc718542b204bbde804d372e691748d08190f163 EvaluationSlotsFinalStatementTypes.lean \
    e5ab6e6a8bf230104333667ad705150768c2978cf82c0be5cd0d0e242ae4c57e NumberSlotInitializationProof.lean \
    bd2160e2de2fa1a2731f5aa884cc25c254fc9ceff74b6a0370ad2db36cf1c0b7 NumberCloneSpec.lean \
    6c1fef7638d1937be91da5150b0206d9e35e422fbe76fe1e8dc23ea1eee3833c NumberCloneProof.lean \
    fc368d64d24a5c6e554b551d5fbad8d463f3a0dff29c05365fe5ea3aa903230d NumberCopyConnections.lean \
    ca057acaf64f0d3dae966ce93e958bcf76510e7517d905579384f37f295b5858 AxiomsNumberStorageProof.txt \
    998c2e98981f86221b308efcfe267095427ddbd4fc2665b9f6725a2b81937531 AxiomsNumberSlotInitializationProof.txt \
    8cb88f61df55ab4fd77d578e0719431cd304ad792c03b668e8ad48871986284e AxiomsNumberCloneProof.txt \
    0c0719021063dd2d4e02f1c962412ef4b943e32fb817ee1ccfdb513dc002d4a6 TrailingZeroScalar.lean \
    05b3a4cf2b883cf41e6024cd86538639de3815b4f360486fe3a0b88c86f2a91f DivisionNumberParts.lean \
    1e5be36004ecb30c30da45f87224063cde01c2b91f2cb92601b7151cdef7d042 TrailingZeroQuantize.lean \
    27e22f6cf9f4f0ff3c96d9cc7298899a5e3716ece3405c11ee44687764baecc5 ModuloNormalize.lean \
    bdc0898ae7c7900ccadcd32c8e531bc0764d7202b08a99de17e1d648249391b7 ModuloNormalizePremises.lean \
    bed32bf9d3441aa364b4b9fded5688c224848a381011a4616fdd1735151c5ec7 DivisionRegisteredProof.lean \
    8baf295a5048dbf88d595ddd133455cce2aea224b416fa64f67d1e4863cf83e8 ArithmeticNormalizeKernel.lean \
    696837c7e99a0f1003ed610e2818755ab74da87e3a6d11c037c1181baece1580 ArithmeticNormalizePadding.lean \
    02e8056e97b952b96a29936a37004c9651e0af66cc0181ac809a2fa1219bc709 BoundaryStore.lean \
    370366024221103fa5bcfad1e40936ea152ff8b4e3132f1f423bee1561555aa2 AggregateRestatement.lean \
    ffd97ca8b9dbe56d1416a396db96edce6c121ea5a62b353d759d027f2eb11af1 RootPublicationTarget.lean \
    449aa9ab22a16dc154c8389424188b8dac190dd158ac304e7ccd5ad3b6c79275 SignedSumStep.lean \
    1358c686fdc6e1d10fba88250034fe75b411abdc40bae69c9a99273d1d5c88c0 CoreQuantizeWords.lean \
    84e07fb73f1abd0085aa505bdd80b6a7a9f8dbf1fb29d32ffec1e1364f09dcd7 NormalizeLinkEquality.lean \
    6ae0f8a3eecd05ef589b68351f757a697d38155bea881f8ea68e920e8b249ece AggregateFields.lean \
    d6393c01bb1fc47cd2581712eadee9e3591c43b4bc69d8bc37ee40c9076034e8 MedianAlignment.lean \
    fc1725fc7681a8fd06cf055fa2054711414aeff3534018d69e8fdeea1965fab5 MedianKeys.lean \
    9d272d4197a0405c7ed4af315eeb14c8401e1cb18e5aaa69b6b123a936546be3 MedianRank.lean \
    e0ea64ff7f5e2643ab40f65c1c1d0721fd3bc885b2d2df81c212aa470bfe6c6a SumAlignment.lean \
    cf8dd388408601c2c7877e8f7a2b98e3512efde90d639b2bf090e07994ce80bf SumByWidth.lean \
    344786ef77314ce06cc9a554b82db16419b8f3bf2fe7890154655c2f5a3bd1ea OperandSumView.lean \
    34700fb55f030fc23df4347da1276276726964f9afa9ff1bdbd6398ccb33dba0 SumScalarAccumulate.lean \
    e84ca44185b7b9c031e8349d5f94ab74c5f0d73dd07405be069f61e415b624c3 SumScalarBoundary.lean \
    46dc18db8e56fd04ca7a25e9ca244aaa88301c28d956288dd4c5af01c1094566 SumScalarExecution.lean \
    6ab5bdfb98377bcbe187708209ab1a41ea6fb6bf69d3abdd09386e4b4f05386b SumScalarFinish.lean \
    ca5827802b908ecf765d46e33c28331f087ae4d55f98b7b43a5bc6a103f357f1 SumScalarRounding.lean \
    1306e112baff6a9b4724f7c860dadbb538bcaba0671140bf9ba87de8cf322195 SumScalarScale.lean \
    0a6e204b2a39dcc2716e20c2cc83762dbdf6dd74056a88b8888dbe8b3ab3ec72 SumWidth.lean \
    edd93f9a761fb8bf4627f6644c9b9420167b8db22f241cf21b0001b5ecf03ef4 AggregatePairProgram.lean \
    2c586652bb496daf32ab5e4b32501bfd52621f98d394c5afb75d71dd51b85879 ExactOperatorCore.lean \
    a4c85801ea5cc560b40639132d503474d75f22c72bdc0a9851b1bda0da7582f4 BinarySlots.lean \
    0eb9cb837870108d2f8562d6bd94951c49b13083b4763d047e64648b6c19ed23 ProgramExecution.lean \
    57214e1e94c500096c7577ba905d2849ec7cb31faa6d4edca27c09d9be7b72c7 ProgramArithmeticExecution.lean \
    21ed1481328ac175a414362eb29e6c8c992559a7bc0390a867383f95db86aadd extracted-paths.txt \
    492c10b50b62585da77e3f1e2b81e91770a2cd7db305a512b567a85ffbcb7c0a proof_sources.py \
    ad497c4d276c5da67970e3f867f2b968bee153b4571ae7d748c605795d95bc9e check-division-export.py | sha -c - ||
    fail 'Fixed proof input checksum mismatch'
python3 -B "$here/proof_sources.py" check "$here" || fail 'Extracted source inventory differs'
mkdir -p "$out/NumericOrder" || fail 'Cannot create numeric ordering output directory'
mkdir -p "$out/ComparisonInfixProbe" || fail 'Cannot create comparison parser output directory'
{ cat "$here/extracted/ComparisonInfixProbe/Funs.lean" && cat <<'LEAN'

def feelite.syntax.parser.Parser.max_depth (_ : feelite.syntax.parser.Parser) : Aeneas.Std.Usize :=
  Aeneas.Std.UScalar.cast .Usize feelite.syntax.parser.MAX_AST_DEPTH
LEAN
} >"$out/ComparisonInfixProbe/Funs.lean" || fail 'Cannot expose the fixed parser depth'
python3 -B "$here/normalize-words-model.py" "$here/extracted/normalize-words-extracted.lean.in" \
    "$out/DecimalNormalizeExtract.lean" || fail 'Cannot prepare decimal normalization model'
python3 -B "$here/prepare-linked-power.py" "$here" "$out" ||
    fail "Cannot link the extracted integer power stage"
root_references="$(python3 "$here/prepare-root-classification.py" "$here" "$out")" ||
    fail 'Cannot prepare the public classification proof for the square root callers'
python3 -B "$here/repair-exact-arithmetic.py" "$here/extracted/NumberDomainProbe.lean" "$out/NumberDomainRepaired.lean" ||
    fail 'Cannot prepare NumberDomainProbe model'
for probe in ExactArithmeticProbe DivisionProbe ModuloProbe QuantizeProbe; do
    python3 -B "$here/repair-exact-arithmetic.py" "$here/extracted/$probe.lean" "$out/$probe.lean" ||
        fail "Cannot prepare $probe model"
done
python3 -B "$here/prepare-try-from-payload.py" "$here" "$out" ||
    fail 'Cannot prepare the emitted i128 conversions'
python3 -B "$here/prepare-normalize-exchange.py" "$here" "$out" ||
    fail 'Cannot prepare the original normalization calls'
python3 -B "$here/prepare-product-zip.py" "$here" "$out" ||
    fail 'Cannot prepare the original multiplication calls'
python3 -B "$here/prepare-combine-zip.py" "$here" "$out" ||
    fail 'Cannot prepare the original equal-width combination calls'
repair_ties="$(python3 -B "$here/check-repair-ties.py" "$here" "$out")" ||
    fail 'A repaired definition has no tying theorem'
python3 -B "$here/repair-exact-arithmetic.py" --link-number-domain \
    "$here/extracted/NumberDomainProbe.lean" "$out/NumberDomainRepaired.lean" "$out/NumberDomainLinked.lean" ||
    fail 'Cannot link the extracted NumberDomainProbe Arc and placement'
normalization_refs="$(python3 "$here/normalize-scale-reference.py" "$here" "$out" "$out/NumberDomainLinked.lean")" ||
    fail 'Cannot prepare isolated normalization scale references'
word_proof_paths="$(python3 "$here/prepare-extracted-word-proofs.py" "$here" "$out")" ||
    fail 'Cannot prepare same-world word proofs'
word_proof_modules=
while IFS= read -r path; do
    case "$path" in
        "$out"/DivisionExtractedWords/*.lean|"$out"/ModuloExtractedWords/*.lean|"$out"/QuantizeExtractedWords/*.lean) ;;
        *) fail 'Unexpected same-world word proof path' ;;
    esac
    path="${path#"$out"/}"
    word_proof_modules+="${path%.lean} "
done <<<"$word_proof_paths"
python3 -B "$here/prepare-extracted-word-proofs.py" "$here" "$out" --modulo-table ||
    fail 'Cannot prepare the modulo power table proof'
python3 -B "$here/prepare-extracted-word-proofs.py" "$here" "$out" --integer-table ||
    fail 'Cannot port the power table proof to the integer probe'
python3 -B "$here/prepare-division-comparison.py" "$here" "$out" ||
    fail 'Cannot port the comparison proofs to the division probe'
python3 "$here/port-exact-scale.py" "$here/IntegerProjectionScale.lean" "$out/ExactArithmeticScale.lean" ||
    fail 'Cannot port scale proof to the exact arithmetic probe'
python3 "$here/port-exact-scale.py" "$here/IntegerProjectionScale.lean" "$out/IntegerProjectionScale.lean" number ||
    fail 'Cannot port scale proof to the number probe'
python3 "$here/port-exact-scale.py" "$here/IntegerProjectionScale.lean" "$out/DivisionArithmeticScale.lean" division "$here/ExactArithmeticStd.lean" ||
    fail 'Cannot port scale proof to the division arithmetic probe'
python3 "$here/prepare-local-scale.py" "$out/DivisionArithmeticScale.lean" "$out/NormalizeExternalScale.lean" ||
    fail 'Cannot port scale proof to the abstract normalization extraction'
python3 "$here/prepare-division-premise-witness.py" "$here/ExactArithmeticPremiseWitness.lean" \
    "$here/DivisionPremiseWitness.lean.in" "$out/DivisionPremiseWitness.lean" ||
    fail 'Cannot prepare the division premise witness'
python3 -B "$here/link-word-division.py" --callers "$out" || fail 'Cannot link word division and the power writer'
python3 -B "$here/link-limb-operation.py" "$out" || fail 'Cannot link the arithmetic operation parameter'
normalize_division_paths="$(python3 "$here/normalize-division-reference.py" "$here" "$out" "$out" "$here" \
    NormalizeModel NormalizeWideContract NormalizeWordDivision NormalizeWordSearch WordOperationModels DivisionTryFromPayload \
    DivisionCombine DivisionMultiply DivisionExchange)" || fail 'Cannot prepare normalization division reference'
normalize_division_modules=
while IFS= read -r path; do
    case "$path" in "$out"/NormalizeDivisionReference/*.lean) ;; *) fail 'Unexpected normalization reference path' ;; esac
    path="${path#"$out"/}"
    normalize_division_modules+="${path%.lean} "
done <<<"$normalize_division_paths"
python3 -B "$here/link-failure-conversions.py" "$out" ||
    fail 'Cannot link runtime failures to the budget, operation and outcome calls'
python3 -B "$here/link-limb-digits.py" --callers "$out" ||
    fail 'Cannot link the digit count into the division probe'
python3 -B "$here/link-signed-add.py" --callers "$out" ||
    fail 'Cannot insert the extracted signed addition into the accumulator'
python3 -B "$here/link-ordered.py" --callers "$out" ||
    fail 'Cannot insert the extracted ordered combination into the variance calculation'
python3 -B "$here/prepare_bindings.py" "$here" "$out" ||
    fail 'Cannot prepare collection types for operand and publication checks'
for module in WordDivisionDigitExtract ReverseWrite WordDivisionInPlace \
    PowerWriterProbe BlockWriterProbe DivisionZip SeparateDivisionProbe \
    WordDivisionModel WordDivisionTraversal SeparateTraversal FixedLimbDivision SliceSearch IteratorItems IteratorOrder \
    ScalarRewrites Spec SpecIndependent SpecEquivalence NumberProbe NumberProbeAxioms \
    RestatementView OrderRestatementView PointerPremiseWitness \
    BoundarySpec BoundaryCallerPremises NumberStorageSpec NumberStorageProof ExactDecimalRefFinalStatementTypes \
    NumberCompareTarget NumberContractDefinitions FinalStatementTypes NumberCmp NumberMultiply PremiseModels \
    ScaleBase ScaleLoop ScaleZero NumberScale ScalePremises NumberMagnitude NumberContracts \
    DivisionComparisonScale DivisionNumberCmp DivisionNumberMagnitude NumberParts DivisionNumberParts \
    NumberComparison FinalStatements \
    NumericOrder/TypesExternal NumericOrder/Types NumericOrder/FunsExternal NumericOrder/Funs \
    DecimalOrderSpec DecimalOrderSign DecimalOrderProof \
    ComparisonInfixProbe/TypesExternal ComparisonInfixProbe/Types ComparisonInfixProbe/FunsExternal ComparisonInfixProbe/Funs \
    ComparisonParseSpec ComparisonParseHostSpec ComparisonParseActions ComparisonParseNode ComparisonParseHost ComparisonParseProof \
    EqualityOperandSpec EqualityOperandWitness EqualityOperandPairs EqualityOperandMap EqualityOperandProof \
    DecnumIntegerProbe IntegerProjectionSpec IntegerProjectionPremises IntegerProjectionFinalStatementTypes IntegerProjectionChecks IntegerProjectionSpecIndependent IntegerProjectionSpecEquivalence \
    IntegerProjectionWords IntegerProjectionExactValue IntegerProjectionScale IntegerProjectionDecimalPowerTable IntegerProjectionDiscard IntegerProjectionFixedI64 IntegerProjectionIntegerParity IntegerProjectionBoundedIntegerEndpoint WordDivisionIntegerPowerContract IntegerProjectionStandardDischarged IntegerProjectionEndpointAgreement \
    PublicationProbe FailureConversions DecimalOperandTypes NormalizeReference/NumberDomainProbe NumberDomainProbe PublicClassificationSpec PublicClassificationPremises PublicClassificationFinalStatementTypes PublicClassificationChecks DecimalNormalForm PublicClassificationSpecIndependent \
    PublicClassificationSpecEquivalence PublicClassificationSpecEquivalenceAxioms PublicClassificationDigits PublicClassificationProof PublicClassificationWriter CoefficientBlockWidth \
    DecimalTrailingZeros \
    DecimalTextRenderingSpec NumberConstructionSpec NumberConstructionAxioms \
    NumberDomainProbeAxioms DecimalTextRenderingMath DecimalTextRenderingPlacement DecimalTextRenderingDigits \
    DecimalTextRenderingHost DecimalTextRenderingDomain DecimalTextRenderingPremises DecimalTextRenderingFinalStatementTypes DecimalTextRenderingChecks DecimalTextRenderingProof \
    NumberInputs NumberIntegers NumberPadding NumberLiteral \
    NumberConstructionFinalStatementTypes NumberConstructionChecks NumberConstructionProof \
    MutableSliceZip DivisionZipAgreement \
    QuantizeProbe DecimalQuantizationSpec DecimalQuantizationPremises QuantizeWordSearch DecimalQuantizationFinalStatementTypes DecimalQuantizationChecks \
    DecimalQuantizationWords DecimalQuantizationDivide DecimalQuantizationDiscard DecimalQuantizationRounding FixedDecimalQuantizationProof \
    DecimalQuantizationSpecIndependent DecimalQuantizationSpecEquivalence DecimalQuantizationSpecEquivalenceAxioms \
    ModuloProbe DecimalModuloSpec DecimalModuloPremises ModuloWordSearch ModuloWordOrder ModuloPadding DecimalModuloFinalStatementTypes DecimalModuloChecks \
    DecimalModuloWords DecimalModuloCarry DecimalModuloWordOperations DecimalModuloPadding ModuloNormalize DecimalModuloRemainderValue ModuloDecimalPowerTable DecimalModuloAlignment DecimalModuloDivision \
    DecimalModuloModularPower DecimalModuloAssembly FixedDecimalModuloProof DecimalModuloSpecIndependent DecimalModuloSpecEquivalence DecimalModuloSpecEquivalenceAxioms \
    PowerMultiplyProbe PowerPrefixMultiplySpec PowerPrefixMultiplyAxioms \
    PowerPrefixMultiplyDefs PowerPrefixMultiplyMath PowerPrefixMultiplyRing PowerPrefixMultiplyStore PowerPrefixMultiplyInner \
    PowerPrefixMultiplySteps PowerPrefixMultiplyCarry PowerPrefixMultiplyOuter PowerPrefixMultiplyChecks PowerPrefixMultiplyProof \
    BoundIncrementProbe BoundIncrementSpec BoundIncrementFrames BoundIncrementDigits \
    BoundIncrementLoop BoundIncrementProof BoundIncrementAxioms \
    ExactArithmeticProbe ExactDecimalArithmeticSpec ExactArithmeticProbeAxioms SeparatedSumBandSpec SeparatedSumBandAxioms \
    ExactDecimalArithmeticSpecIndependent ExactDecimalArithmeticSpecEquivalence ExactDecimalArithmeticSpecEquivalenceAxioms ExactDecimalArithmeticChecks \
    ExactDecimalArithmeticCanonical DecimalPadding ExactDecimalArithmeticPremises ArithmeticWordSearch ArithmeticWordOrder ExactDecimalArithmeticFinalStatementTypes ExactDecimalArithmeticGap \
    ExactDecimalArithmeticWords ExactDecimalArithmeticCarry ExactDecimalArithmeticAlignment \
    ExactDecimalArithmeticWordOperations ExactDecimalArithmeticArithmetic ExactDecimalArithmeticAlignedSum ExactDecimalArithmeticSmallGap \
    ExactDecimalArithmeticNonzeroSum ExactDecimalArithmeticAssembly ExactDecimalArithmeticProof \
    ExactCombineBody ExactCombineModular LimbOperation ExactArithmeticRadixCombine ActiveLimbMultiplyActual ActiveLimbMultiplyValue ActiveLimbMultiplyOuter ExactArithmeticActiveMultiply ExactArithmeticFromWords \
    SeparatedSumBandDecision SeparatedSumBandDominance SeparatedSumBandStorage SeparatedSumBandChecks SeparatedSumBandProof \
    DivisionBase LimbDigitsCall DivisionProbe DivisionSpec DivisionCorePremises DivisionWordSearch DivisionWordOrder ProductDecimalFactorsSpec ProductDecimalFactorsAxioms \
    RestoringSquareRootSpec RestoringSquareRootAxioms \
    AggregateDigitStreamSpec AggregateDigitStreamAxioms \
    LogSeriesBoundsSpec LogSeriesBoundsAxioms \
    DivisionFinalStatementTypes DivisionChecks \
    DivisionWordProofs DivisionNormalize DivisionEntry DivisionFactors DivisionCarry DivisionWordOperations DivisionQuotientWords \
    ProductDecimalFactorsArithmetic ProductDecimalFactorsRows ProductDecimalFactorsChecks ProductDecimalFactorsSplit ProductDecimalFactorsProof \
    SumDecimalAlignmentSpec SumDecimalAlignmentShift SumDecimalAlignmentPremises SumDecimalAlignmentStep \
    SumDecimalAlignmentInto SumDecimalAlignmentLoop SumDecimalAlignmentProof \
    SignedSumAccumulatorSpec SignedSumAccumulatorLex SignedSumAccumulatorOrder SignedSumAccumulatorAdd \
    SignedSumAccumulatorPremises SignedSumAccumulatorCompose SignedSumAccumulatorProof \
    SumBandFoldSpec SumBandFoldBorrow SumBandFoldPlan SumBandFoldSize \
    SumBandFoldGrowth SumBandFoldMerge SumBandFoldProgress SumBandFoldChain SumBandFoldFinish \
    SumBandFoldJoin SumBandFoldProof FoldBandProbe BandFolding \
    DivisionLimbQuotient DivisionWordMultiply DivisionDecimal DivisionExactArithmetic DivisionIncrement DivisionQuantumArithmetic \
    LogSeriesBoundsArithmetic LogSeriesBoundsLimits LogSeriesBoundsBuilder LogSeriesBoundsGrid \
    LogSeriesBoundsSeries \
    TranscendentalInputSpec TranscendentalInputCopy \
    RestoringSquareRootPremises RestoringSquareRootStep RestoringSquareRootDigit RestoringSquareRootTrial RestoringSquareRootShift \
    RestoringSquareRootChoice RestoringSquareRootBody RestoringSquareRootChecks RestoringSquareRootProof \
    SquareRootResultStorageTarget SquareRootResultStorageSpec SquareRootResultStoragePremises SquareRootResultStorageProof \
    SumGroupsSpec SumGroupsPadding SumGroupsArrange SumGroupsPair \
    SumGroupsPartition SumGroupsTrace SumGroupsOrigin SumGroupsSum SumGroupsSeparate \
    SumGroupsJoin SumGroupsProof \
    SumSpanRejectionSpec SumSpanRejectionStorage SumSpanRejectionGap SumSpanRejectionLower \
    SumSpanRejectionPair SumSpanRejectionSmall SumSpanRejectionLead SumSpanRejectionDominance SumSpanRejectionWide \
    SumSpanRejectionJoin SumSpanRejectionProof \
    SumAcrossBandsSpec SumAcrossBandsCapacity SumAcrossBandsInputs SumAcrossBandsPlan \
    SumAcrossBandsEdge SumAcrossBandsProgress SumAcrossBandsChain SumAcrossBandsRun SumAcrossBandsStart \
    SumAcrossBandsJoin SumAcrossBandsProof \
    RootOutcome SquareRootScaleGridSpec SquareRootScaleGridZero SquareRootScaleGridTiny SquareRootScaleGridProof \
    AggregateDigitStreamDigit AggregateDigitStreamAppend AggregateDigitStreamOverflow AggregateDigitStreamChecks AggregateDigitStreamProof \
    AggregateDecimalDownshiftSpec AggregateDecimalDownshiftPremises AggregateDecimalDownshiftPrefix AggregateDecimalDownshiftTail \
    AggregateDecimalDownshiftRemainder AggregateDecimalDownshiftMid AggregateDecimalDownshiftRound AggregateDecimalDownshiftChoice \
    AggregateDecimalDownshiftDiscard AggregateDecimalDownshiftProof \
    DivisionLimbQuotientNarrow DivisionQuantumControl DivisionQuantumPrimitiveContracts \
    DivisionQuantumModelArithmetic \
    DivisionQuantumModelInvariant DivisionQuantumModelAppend DivisionQuantumModelFinish DivisionQuantumModelLoop \
    DecimalPowerTable DivisionQuantumScalarWidth DivisionQuantumNegativeShift DivisionQuantumModelNarrow \
    DivisionQuantumScalarPadding DivisionQuantumScalarDiscard \
    AggregateDecimalExpansionSpec AggregateDecimalExpansionExpand AggregateDecimalExpansionStop AggregateDecimalExpansionChoice \
    AggregateDecimalExpansionCarry AggregateDecimalExpansionReject AggregateDecimalExpansionJoin AggregateDecimalExpansionProof \
    SquareRootMidpointSpec SquareRootMidpointReady SquareRootMidpointDirect \
    SquareRootMidpointChoice SquareRootMidpointRestoreJoin SquareRootMidpointJoin SquareRootMidpointProof \
    SquareRootStorageDecisionSpec SquareRootStorageDecisionGeometry SquareRootStorageDecisionRounding \
    SquareRootStorageDecisionStorage SquareRootStorageDecisionPremises SquareRootStorageDecisionJoin SquareRootStorageDecisionProof \
    ScaledRadicandSpec ScaledRadicandCut ScaledRadicandDivision ScaledRadicandDigits \
    ScaledRadicandScale ScaledRadicandLayout ScaledRadicandDomain ScaledRadicandJoin ScaledRadicandProof \
    MeanQuotientSpec MeanQuotientStart MeanQuotientValue MeanQuotientSpace \
    MeanQuotientDown MeanQuotientUp MeanQuotientRefusal MeanQuotientJoin MeanQuotientProof \
    SampleVarianceMomentSpec SampleVarianceMomentPlan SampleVarianceMomentMeasure SampleVarianceMomentRow \
    SampleVarianceMomentProfile SampleVarianceMomentPairs SampleVarianceMomentFold SampleVarianceMomentExact SampleVarianceMomentBounds \
    SampleVarianceMomentEncoding SampleVarianceMomentReady SampleVarianceMomentJoin SampleVarianceMomentProof \
    DivisionFinish DivisionExact DivisionQuantum DivisionDirected DivisionHalfEven DivisionProof DivisionRegisteredProof DivisionProofAxioms \
    DivisionSpecIndependent DivisionValueBridges DivisionRelations DivisionRelationAxioms DivisionIndependentTarget \
    DivisionNormalizeCanonical \
    $normalization_refs DecimalNormalizeExtract NormalizeExchange ArithmeticExchange DivisionExchange ModuloExchange QuantizeExchange NumberDomainExchange ZipWriteback \
    ArithmeticCombine DivisionCombine ModuloCombine NumberDomainCombine \
    ArithmeticMultiply DivisionMultiply ModuloMultiply NumberDomainMultiply \
    ExactArithmeticTryFromPayload DivisionTryFromPayload \
    TrailingZeroWords TrailingZeroRemainder NormalizeModel TrailingZeroKernel TrailingZeroScalar TrailingZeroPadding NormalizeOuter \
    NormalizeStorage \
    NormalizeTerminal NormalizeComplete NormalizeTrimLink NormalizeWordSearch NormalizeWordDivision WordDivisionQuantizeContract NormalizeScaleLink \
    NormalizeProof WordOperationModels NormalizePremiseWitness \
    NormalizeExtractedBridge NormalizeResultCorrespondence \
    NormalizeWideRefusal NormalizeWideContract \
    $normalize_division_modules \
    DivisionArithmeticScale $word_proof_modules DivisionPremiseWitness NormalizeInstances \
    NormalizeExternalScale NormalizeWideExternalModel LocalNormalizationAndDivisionContracts \
    PaddingRemoval NormalizeArithmeticContract ExactArithmeticScale NormalizeArithmeticPrimitives ExactArithmeticStd ArithmeticNormalizePadding ArithmeticNormalizeKernel ExactArithmeticWithNormalization ExactArithmeticPremiseWitness \
    TranscendentalIntervalKernelMath TranscendentalIntervalKernelSpec EqualWidthFromWords TranscendentalIntervalKernelWidth TranscendentalIntervalKernelTicks \
    TranscendentalIntervalKernelCore TranscendentalIntervalKernelPipe TranscendentalIntervalGuard TranscendentalIntervalKernelFinal \
    LogIntervalKernelMath LogIntervalKernelPipe LogIntervalKernelSpec LogIntervalKernelFinal \
    TranscendentalIntervalKernelReduce TranscendentalIntervalKernelExp \
    TranscendentalIntervalBasic TranscendentalIntervalScale TranscendentalIntervalDivideLoop TranscendentalIntervalDivide \
    TranscendentalIntervalDivideWords TranscendentalIntervalRound TranscendentalIntervalRoundCases TranscendentalIntervalTimes \
    TranscendentalIntervalKernelAssemble LogIntervalKernelAssemble \
    LogIntervalKernelRound \
    TranscendentalIntervalKernelBoundary LogIntervalKernelSeries LogIntervalKernelLoop \
    TranscendentalIntervalKernelModel \
    MeanQuotientCalculate RoundedPowerCallees PowerSubtractProbe NonZeroConstruction MeanQuotientRunSpec MeanQuotientRunBase MeanQuotientRunTail MeanAccumulatorTrim MeanQuotientRunLoop \
    SumStorage SumStorageContract \
    MeanQuotientRunShape MeanQuotientRunLimits MeanQuotientRunProof MeanQuotientRunModel \
    SampleRatioProbe SampleRatioProbeAxioms \
    RoundedIntervalStore RoundedIntervalValue ExpLogKernelInputs ExpZero ExpLogExactness \
    ExpLogAccuracySpec ExpLogRationalIrrationality ExpLogKernelPremises ExpLogAccuracyProof ExpLogRepresentationIndependence \
    ExpLogKernelDischargedPremises ExpLogKernelPremiseModel \
    ExpLogLimbMultiplication ExpLogScalarPremises ExpLogScalarKernels ExpLogScalarPremiseModel \
    ExactProductCallees SampleRatioScalingSpec SampleRatioScaling SampleRatioSpec \
    StoredResultSpec ExactProductControl NormalizeFromLeaves \
    MeanKernelSpec ExactProductSpec SampleRatioDigits \
    MeanKernelModel MeanKernelProof MeanGrouping MeanFinish AggregateDivision ProductArithmetic AggregateArithmetic ExactProductWords \
    ExactProductProof SampleRatioScaledPrepare SampleRatioCompose SampleRatioScaledTail \
    SampleRatioScaled SampleRatioProof DecimalSqrtProof SampleRatioCombine \
    SampleRatioLeaves AddToWords AddToSign AddTo LimbTraversal MappedWords SignedTraversal SignedSumStep \
    OrderedWords OrderedTraversal \
    DecimalStorage DecimalStorageChecks DecimalSumSpan DecimalRootGrid StoredRoot DecimalSum BandMerge DecimalRoot DecimalVariance RootTick DecimalAggregate DecimalMean PublicAggregates AggregatePrecision PublicSum \
    $root_references DecimalClassification DecimalStoredNumber BoundaryCommon RootCallers BoundaryStore IdentifierCall TranscendentalCalls VariancePrepareCalls RootPublicationTarget DecimalRootCaller AggregateRestatement AggregateFields MedianSelection MedianAlignment MedianKeys MedianRank SumLink MedianPair MeanPrecision AggregateTerms MedianComparator MedianSortCalls MedianOrder AggregateContracts AggregateCalls \
    BandIterator BandSplitProbe BandGrouping BandGuard BandWalk BandSurvivors BandFinish \
    ExpandedSum ExactSum NearestRoot MeanFromWords \
    ContextComparison ContextKeys ContextEquality DistinctRows DistinctOrder \
    DistinctTraversal DistinctScalars DistinctRepresentatives \
    SampleRatioIntegrationAxioms \
    ExactProductPremiseModel NormalizeLeafPremiseModel SampleRatioLeafPremiseModel \
    VarianceWords VarianceFold VarianceFinish \
    VarianceCalculate VarianceCaller DeviationPrecision VariancePreparation DecimalDigitCount PublicDeviation VariancePremises \
    VarianceIntegrationAxioms; do
    case "$module" in
        ComparisonInfixProbe/Funs|NumericOrder/Types|NumericOrder/TypesExternal|DecnumIntegerProbe|NumberProbe|NumberDomainProbe|PublicationProbe|DecimalOperandTypes|ExactArithmeticProbe|DivisionBase|LimbDigitsCall|DivisionProbe|RootCallers|MeanQuotientCalculate|ModuloProbe|QuantizeProbe|DivisionExtractedWords/*|ModuloExtractedWords/*|QuantizeExtractedWords/*|ExactArithmeticScale|DivisionArithmeticScale|NormalizeExternalScale|DivisionPremiseWitness|NormalizeReference/*|RootReference/*|NormalizeDivisionReference/*|DecimalNormalizeExtract|ArithmeticExchange|DivisionExchange|ModuloExchange|QuantizeExchange|NumberDomainExchange|ExactArithmeticTryFromPayload|DivisionTryFromPayload) root="$out" ;;
        DivisionComparisonScale|DivisionNumberCmp|DivisionNumberMagnitude|IntegerProjectionScale|IntegerProjectionDecimalPowerTable|ModuloDecimalPowerTable|ArithmeticCombine|DivisionCombine|ModuloCombine|NumberDomainCombine) root="$out" ;;
        ArithmeticMultiply|DivisionMultiply|ModuloMultiply|NumberDomainMultiply) root="$out" ;;
        *) root="$here" ;;
    esac
    printf '%s\t%s\n' "$root" "$module" >>"$out/modules-first.list" || fail 'Cannot register a module'
done
compile_modules "$out/modules-first.list"
if ! lean "$out/NumberDomainLinked.lean" >"$out/NumberDomainLinked.log" 2>&1; then
    cat "$out/NumberDomainLinked.log" >&2
    fail 'Cannot compile the linked number domain probe'
fi
if [[ -s "$out/NumberDomainLinked.log" ]]; then
    cat "$out/NumberDomainLinked.log" >&2
    fail 'Unexpected diagnostic in the linked number domain probe'
fi
models="$here/extracted/ExactArithmeticProbe.lean,$here/extracted/DivisionProbe.lean,$here/extracted/ModuloProbe.lean"
models="$models,$here/extracted/QuantizeProbe.lean,$here/extracted/DecnumIntegerProbe.lean,$here/extracted/NumberProbe.lean"
domain_digits="$(python3 -B "$here/port-domain-digit-count.py" "$here" "$out")" ||
    fail 'Cannot port the digit-count proofs to the number domain model'
ported="$(python3 "$here/core-world.py" "$here" "$models" "$here/extracted/NumberDomainProbe.lean" "$out" \
    --share-number-contracts --generated ExactArithmeticScale,IntegerProjectionDecimalPowerTable,ModuloDecimalPowerTable \
    ExactDecimalArithmeticProof DivisionProof DivisionRelations DivisionQuantumModelNarrow DivisionNormalizeCanonical \
    FixedDecimalQuantizationProof DecimalQuantizationSpecEquivalence FixedDecimalModuloProof DecimalModuloSpecEquivalence \
    IntegerProjectionIntegerParity IntegerProjectionSpecEquivalence IntegerProjectionFixedI64 IntegerProjectionBoundedIntegerEndpoint NumberComparison \
    ExactArithmeticRadixCombine ExactArithmeticActiveMultiply QuantizeIncrement QuantizeExtractedWordProof NormalizeModel NormalizeArithmeticPrimitives NormalizeWordDivision \
    ArithmeticWordSearch DivisionWordSearch ModuloWordSearch QuantizeWordSearch NormalizeWordSearch \
    ArithmeticWordOrder DivisionWordOrder ModuloWordOrder)" ||
    fail 'Cannot rewrite the kernel proofs for the Core model'
for module in $(printf 'CoreWorld/%s\n' $ported) $domain_digits BoundaryResults BoundaryCallerSpec OperandCalls IntegerValueCalls IntegerValues OperatorOperands \
    BoundaryPowerSpec PowerPreparationFrame PowerScaleWiden NarrowPower BoundaryPowerPremises BoundaryPremiseModels \
    BoundaryFinalStatementTypes BoundaryArithmeticProof BoundaryDivisionProof BoundaryModuloProof \
    BoundaryRoundProof BoundaryParityProof BoundaryOperatorProof BoundaryEndpointProof \
    BoundaryExponentProof BoundaryScaleProof BoundaryPowerProof BoundaryProof \
    DecimalArithmetic DecimalQuantize DecimalDivision ArithmeticPrecision LinkedArithmetic \
    FinitePrecision RemainderPrecision DivisionRounding DivisionPrecision QuantizePrecision \
    PowerDigitsProbe RoundedPowerDriverCallees RoundedPowerDriverSpec \
    PowerOperationSpec RoundedPowerDriverProof PowerOperationProof \
    RoundedPowerStageBoundArithmetic RoundedPowerStageBoundDigitWriter TrailingZeroDigits RoundedPowerStageBoundDigits \
    RoundedPowerStageBoundProof PowerOperationStageBoundProof \
    PowerDigitZip PowerAssignProbe PowerStageProbe RoundedPowerSpec RoundedPowerArithmetic \
    RoundedPowerBracket RoundedPowerStage RoundedPowerRounding \
    RoundedPowerQuantize RoundedPowerReciprocal RoundedPowerMultiplySpec \
    RoundedPowerWords RoundedPowerExtractedSpec \
    RoundedPowerWriterTrim RoundedPowerDigitWriter RoundedPowerWriterBounds \
    RoundedPowerWriterTop RoundedPowerWriterCore RoundedPowerWriterContractBridge \
    PowerOperationWriterBridge RoundedPowerDecimalDigits RoundedPowerMultiplyProof \
    RoundedPowerExtractedSteps RoundedPowerExtractedLoops RoundedPowerQuantizeProof \
    RoundedPowerReciprocalProof PowerSubtract RoundedPowerExtractedProof RoundedPowerFromWordsProof CoreByteSearch PowerDigitsByteSearch PowerDigitWrite \
    RoundedPowerStageBoundMutationWitnesses RoundedPowerStageScale RoundedPowerStageOrder RoundedPowerCoreOrder PowerAggregatePremises \
    RoundedPowerStagePadding RoundedPowerStageCallees RoundedPowerStageHalfEven \
    RoundedPowerWriterModel BlockWriter DivisionResults ArithmeticDivision \
    ArithmeticMultiplyValue DivisionMultiplyValue ModuloMultiplyValue NumberDomainMultiplyValue \
    ArithmeticProduct ModuloNormalizePremises ModuloProduct WideProduct ModuloWords \
    WordDivisionContracts DivisionWords \
    WordDivisionPowerWriterContract TrailingZeroQuantize QuantizeWords WordIterLex \
    RoundedPowerDriverValue RoundedPowerDriverValueControls RoundedPowerComparison \
    RoundedPowerOperationReturned RoundedPowerOperationCoherence RoundedPowerOverflowThreshold \
    RoundedPowerZeroThreshold RoundedPowerPublication RoundedPowerOperationOutcomes PowerNullDispatch RoundedPowerRepresentation \
    RoundedPowerComposition PowerQuantization PowerAssign PowerReciprocal DecimalPower CoefficientWriterAgreement RoundedPowerKernelBridge \
    PowerStageLink LinkedPowerCalls RoundedPowerLinked PowerWriterClassification \
    WordDivisionAgreement WordDivisionCallers WordDivisionArithmetic \
    RepeatedSample \
    RootStorage TranscendentalStorage \
    TranscendentalCaller \
    TranscendentalEquality \
    Identifier \
    ExpLogShared WordDivisionProjection WordDivisionDiscard \
    LimbDigitCount ExpLogKernelDigitCount CorePadding DecimalClassificationProved DigitStorage CoreNormalization CoreQuantizeWords BoundaryDigits LoopEmbedding \
    OperationBudgetProbe PowerBudgetInputs PowerScaleInputs PowerBudgetOperation \
    PowerAccountSpend PowerAccountCaller \
    TranscendentalInputs \
    PowerAccountResults \
    PrepareInputProbe InputCapacity InputLookup InputRow PreparedInputCalls InputValue \
    SlotHasherProbe SlotHasherReturns \
    DiagnosticText IterationProbe IterationNumber IterationCursor IterationRejection \
    PowerDiagnostics PowerCompletion OutcomeCalls OutcomeExecution OutcomeProjection OutcomeDelivery \
    BinaryCalls NumericDispatch OrderingNumbers OrderingResult OrderingChecks EqualityDispatch \
    PowerBinary PowerCharge PowerPass PowerLoop \
    CoreDivision PowerWriterWordSearch CoreWriter RootCallerDigits RootArithmetic RootKernelCalls ExpLogKernelCalls DecimalRender DecimalConversion SignPadding IntegerBoundary CapturedWriter WriterCapture PowerPreparation PowerAgreement RootMidpoint \
    ExactBoundary \
    StoragePremiseWitness ProductIteratorWitness PreparedInputPremiseWitness IterationPremiseWitness OrderPremiseWitness MeanScratchPremiseWitness \
    BinaryArithmetic BinaryDivision BinaryNumbers BinaryText RenderCalls RenderText RenderValue RenderFrames RenderContainers RenderSpelling RenderNested RenderCharge RenderDispatch JsonCalls JsonWriter JsonNumbers JsonPublic \
    JsonEscape JsonUnicode JsonLeaves JsonRows JsonFields JsonContainers JsonTree JsonNested ScalarCalls ScalarDivision ScalarModulo ScalarRound ScalarSingle; do
    case "$module" in
        CoreWorld/*|LinkedPowerCalls|OperationBudgetProbe|OperandCalls|BinaryCalls|ArithmeticProduct|ModuloProduct|WideProduct) root="$out" ;;
        ArithmeticMultiplyValue|DivisionMultiplyValue|ModuloMultiplyValue|NumberDomainMultiplyValue|IterationProbe) root="$out" ;;
        *) root="$here" ;;
    esac
    printf '%s\t%s\n' "$root" "$module" >>"$out/modules-second.list" || fail 'Cannot register a module'
done
compile_modules "$out/modules-second.list"
for module in $repair_ties; do
    [[ -f "$out/$module.olean" ]] || fail "Tying module not compiled: $module"
done
axioms() {
    file="Axioms$1.txt"
    shift
    for module in "$@"; do cat "$out/$module.log" || fail "Cannot read $module axiom log"; done >"$out/$file"
    diff -u "$file" "$out/$file" || fail "Axiom report mismatch: $file"
}
axioms SpecEquivalence SpecEquivalence
axioms NumberProbe NumberProbeAxioms
axioms PowerPrefixMultiply PowerPrefixMultiplyAxioms PowerPrefixMultiplyChecks PowerPrefixMultiplyProof
axioms BoundIncrement BoundIncrementAxioms
axioms ExactArithmeticProbe ExactArithmeticProbeAxioms
axioms NumberCompareTarget NumberCompareTarget
axioms PremiseModels PremiseModels
axioms NumberScale NumberMultiply ScaleBase ScaleLoop ScaleZero NumberScale ScalePremises
axioms NumberMagnitude NumberCmp NumberMagnitude NumberContractDefinitions NumberContracts
axioms NumberComparison NumberParts DivisionNumberParts NumberComparison
axioms DecimalOrder DecimalOrderProof
axioms ComparisonParse ComparisonParseProof
axioms EqualityOperand EqualityOperandProof
axioms IntegerProjectionSpecEquivalence IntegerProjectionSpecEquivalence
axioms IntegerProjectionFixedI64 IntegerProjectionFixedI64
axioms IntegerProjectionIntegerParity IntegerProjectionIntegerParity
axioms IntegerProjectionBoundedIntegerEndpoint IntegerProjectionBoundedIntegerEndpoint
axioms IntegerProjectionStandardDischarged IntegerProjectionStandardDischarged
axioms IntegerProjectionEndpointAgreement IntegerProjectionEndpointAgreement
axioms NumberDomainProbe NumberDomainProbeAxioms
axioms NumberConstruction NumberConstructionAxioms
axioms NumberStorageProof NumberStorageProof
axioms PublicClassificationProof PublicClassificationProof PublicClassificationWriter
axioms DecimalTextRenderingChecks DecimalTextRenderingChecks
axioms DecimalTextRenderingProof DecimalTextRenderingProof
axioms NumberConstructionChecks NumberConstructionChecks
axioms NumberConstructionProof NumberConstructionProof
axioms PublicClassificationSpecEquivalence PublicClassificationSpecEquivalenceAxioms
axioms FixedDecimalQuantizationProof FixedDecimalQuantizationProof
axioms DecimalQuantizationSpecEquivalence DecimalQuantizationSpecEquivalenceAxioms
axioms FixedDecimalModuloProof FixedDecimalModuloProof DecimalModuloPremises
axioms DecimalModuloSpecEquivalence DecimalModuloSpecEquivalenceAxioms
axioms ExactDecimalArithmeticSpecEquivalence ExactDecimalArithmeticSpecEquivalenceAxioms
axioms ExactDecimalArithmeticChecks ExactDecimalArithmeticChecks
axioms SeparatedSumBand SeparatedSumBandAxioms SeparatedSumBandChecks SeparatedSumBandProof
axioms ExactDecimalArithmeticProof ExactDecimalArithmeticProof ExactDecimalArithmeticPremises ExactDecimalArithmeticCanonical
axioms LimbOperation LimbOperation
axioms ExactArithmeticFromWords ExactArithmeticRadixCombine ActiveLimbMultiplyActual ActiveLimbMultiplyValue \
    ActiveLimbMultiplyOuter ExactArithmeticActiveMultiply ExactArithmeticFromWords
axioms ProductDecimalFactors ProductDecimalFactorsAxioms ProductDecimalFactorsChecks ProductDecimalFactorsProof
axioms SumDecimalAlignment SumDecimalAlignmentProof
axioms SignedSumAccumulator SignedSumAccumulatorProof
axioms SumBandFold SumBandFoldProof
axioms BandFolding BandFolding
axioms BandMerge BandMerge
axioms SumGroups SumGroupsProof
axioms SumSpanRejection SumSpanRejectionProof
axioms SumAcrossBands SumAcrossBandsProof
axioms SumStorage SumStorageContract
axioms RestoringSquareRoot RestoringSquareRootAxioms RestoringSquareRootChecks RestoringSquareRootProof
axioms SquareRootResultStorage SquareRootResultStorageProof
axioms SquareRootScaleGrid SquareRootScaleGridProof
axioms AggregateDigitStream AggregateDigitStreamAxioms AggregateDigitStreamChecks AggregateDigitStreamProof
axioms AggregateDecimalDownshift AggregateDecimalDownshiftProof
axioms AggregateDecimalExpansion AggregateDecimalExpansionProof
axioms SquareRootMidpoint SquareRootMidpointProof
axioms SquareRootStorageDecision SquareRootStorageDecisionProof
axioms ScaledRadicand ScaledRadicandProof
axioms MeanQuotient MeanQuotientProof
axioms SampleVarianceMoment SampleVarianceMomentProof
axioms LogSeriesBounds LogSeriesBoundsAxioms LogSeriesBoundsGrid LogSeriesBoundsSeries
axioms ExpLogKernels TranscendentalIntervalKernelPipe TranscendentalIntervalGuard LogIntervalKernelPipe TranscendentalIntervalKernelReduce TranscendentalIntervalKernelExp \
    TranscendentalIntervalBasic TranscendentalIntervalScale TranscendentalIntervalDivideLoop TranscendentalIntervalDivide TranscendentalIntervalDivideWords TranscendentalIntervalRound TranscendentalIntervalRoundCases \
    TranscendentalIntervalTimes RoundedIntervalStore RoundedIntervalValue ExpLogKernelInputs ExpZero \
    TranscendentalIntervalKernelAssemble LogIntervalKernelAssemble LogIntervalKernelRound TranscendentalIntervalKernelBoundary LogIntervalKernelSeries LogIntervalKernelLoop \
    ExpLogExactness ExpLogKernelPremises ExpLogKernelDischargedPremises
axioms ExpLogKernelPremiseModel TranscendentalIntervalKernelModel ExpLogKernelPremiseModel
axioms DecimalTrailingZeros DecimalTrailingZeros
axioms DecimalClassificationProved DecimalClassificationProved
axioms DigitStorage DigitStorage
axioms CoreCombineMultiply CoreWorld/ExactArithmeticRadixCombine CoreWorld/ActiveLimbMultiplyActual \
    CoreWorld/ActiveLimbMultiplyValue CoreWorld/ActiveLimbMultiplyOuter CoreWorld/ExactArithmeticActiveMultiply
axioms CoreNormalization CorePadding CoreWorld/NormalizeArithmeticPrimitives CoreNormalization
axioms BoundaryDigits BoundaryDigits
axioms ExpLogKernelDigitCount ExpLogKernelDigitCount
axioms MeanQuotientRun MeanQuotientRunModel
axioms SampleRatioProbe SampleRatioProbeAxioms
axioms SampleRatioIntegration SampleRatioIntegrationAxioms
axioms StoredRoot DecimalRootGrid StoredRoot
axioms RootTick RootTick
axioms DecimalArithmetic DecimalStorageChecks DecimalArithmetic
axioms DecimalQuantize DecimalQuantize
axioms DecimalDivision DecimalDivision
axioms DecimalRootCaller DecimalRootCaller RootCallerDigits
axioms MedianPair MedianPair
axioms VarianceIntegration VarianceIntegrationAxioms
axioms DecimalMean DecimalMean
axioms PublicAggregates PublicAggregates
axioms PublicSum PublicSum
axioms AggregateTerms AggregateTerms
axioms MedianOrder MedianOrder
axioms MeanFromWords MeanFromWords
axioms ArithmeticPrecision ArithmeticPrecision
axioms MeanPrecision MeanPrecision
axioms FinitePrecision FinitePrecision
axioms RemainderPrecision RemainderPrecision
axioms DivisionPrecision DivisionPrecision
axioms RoundedPowerRepresentation RoundedPowerRepresentation
axioms DeviationPrecision DeviationPrecision
axioms AggregatePrecision AggregatePrecision
axioms QuantizePrecision QuantizePrecision
axioms VariancePreparation VariancePreparation
axioms PowerAggregatePremises PowerAggregatePremises
axioms LinkedArithmetic LinkedArithmetic
axioms PowerNullDispatch PowerNullDispatch
axioms RenderValue RenderText RenderValue
axioms RenderCharge RenderCharge
axioms RenderDispatch RenderDispatch
axioms JsonPublic JsonPublic
axioms JsonNested JsonUnicode JsonNested
axioms IntegerValues IntegerValues
axioms OperatorOperands OperatorOperands
axioms CoefficientWriterAgreement CoefficientWriterAgreement
axioms CoefficientBlockWidth CoefficientBlockWidth
axioms DecimalDigitCount DecimalDigitCount
axioms PowerWriterClassification PowerWriterClassification
axioms MeanFinish MeanFinish
axioms MeanGrouping MeanGrouping
axioms AddToWords AddToWords
axioms AddToSign AddToSign
axioms AggregateCalls AggregateCalls
axioms ContextEquality ContextComparison ContextKeys ContextEquality
axioms DistinctRepresentatives DistinctRows DistinctOrder DistinctTraversal DistinctRepresentatives
axioms DistinctScalars DistinctScalars
axioms ExpandedSum ExpandedSum
axioms ExactSum ExactSum
axioms NearestRoot NearestRoot
axioms DecimalStoredNumber DecimalStoredNumber
axioms AddTo AddTo
axioms LimbTraversal LimbTraversal
axioms SignedTraversal SignedTraversal
axioms OrderedTraversal OrderedTraversal
axioms PublicDeviation PublicDeviation
axioms DecimalAggregate DecimalSum DecimalRoot DecimalVariance DecimalAggregate
axioms RoundedPowerComparison RoundedPowerComparison
axioms RoundedPowerComposition RoundedPowerComposition
axioms PowerAssign PowerAssign
axioms PowerSubtract PowerSubtract
axioms SeparateTraversal SeparateTraversal
axioms DivisionZipAgreement DivisionZipAgreement
axioms DivisionResults DivisionResults
axioms DivisionWords DivisionWords
axioms ArithmeticProduct ArithmeticProduct
axioms ModuloProduct ModuloProduct
axioms ModuloWords ModuloWords
axioms WideProduct WideProduct
axioms ArithmeticMultiply ArithmeticMultiply
axioms DivisionMultiply DivisionMultiply
axioms ModuloMultiply ModuloMultiply
axioms NumberDomainMultiply NumberDomainMultiply
axioms ArithmeticMultiplyValue ArithmeticMultiplyValue
axioms DivisionMultiplyValue DivisionMultiplyValue
axioms ModuloMultiplyValue ModuloMultiplyValue
axioms NumberDomainMultiplyValue NumberDomainMultiplyValue
axioms ArithmeticCombine ArithmeticCombine
axioms DivisionCombine DivisionCombine
axioms ModuloCombine ModuloCombine
axioms NumberDomainCombine NumberDomainCombine
axioms NormalizeExchange NormalizeExchange
axioms ArithmeticExchange ArithmeticExchange
axioms DivisionExchange DivisionExchange
axioms ModuloExchange ModuloExchange
axioms NumberDomainExchange NumberDomainExchange
axioms ArithmeticDivision ArithmeticDivision
axioms CoreDivision CoreDivision
axioms RootArithmetic RootArithmetic
axioms RootKernelCalls RootKernelCalls
axioms ExpLogKernelCalls ExpLogKernelCalls
axioms AggregateDivision AggregateDivision
axioms SignPadding SignPadding
axioms IntegerBoundary IntegerBoundary
axioms PowerPreparation PowerPreparation
axioms PowerWriterWordSearch PowerWriterWordSearch
axioms TrailingZeroDigits TrailingZeroDigits
axioms CoreByteSearch CoreByteSearch
axioms PowerDigitsByteSearch PowerDigitsByteSearch
axioms CoreWriter CoreWriter
axioms DecimalRender DecimalRender
axioms DecimalConversion DecimalConversion
axioms BlockWriter BlockWriter
axioms WordDivisionTraversal WordDivisionTraversal
axioms QuantizeWords QuantizeWords
axioms SliceSearch SliceSearch
axioms QuantizeWordSearch QuantizeWordSearch
axioms ArithmeticWordSearch ArithmeticWordSearch
axioms DivisionWordSearch DivisionWordSearch
axioms ModuloWordSearch ModuloWordSearch
axioms NormalizeWordSearch NormalizeWordSearch
axioms IteratorOrder IteratorOrder
axioms ArithmeticWordOrder ArithmeticWordOrder
axioms DivisionWordOrder DivisionWordOrder
axioms ModuloWordOrder ModuloWordOrder
axioms RoundedPowerCoreOrder RoundedPowerCoreOrder
axioms ExactBoundary ExactBoundary
axioms PowerAgreement PowerAgreement
axioms RootMidpoint RootMidpoint
axioms PowerReciprocal PowerReciprocal
axioms PowerDigitWrite PowerDigitWrite
axioms PowerQuantization PowerQuantization
axioms PowerOperationWriterBridge PowerOperationWriterBridge
axioms RoundedPowerOperation RoundedPowerOperationReturned RoundedPowerOperationCoherence RoundedPowerOperationOutcomes
axioms RoundedPowerDriverValue RoundedPowerDriverValue RoundedPowerDriverValueControls RoundedPowerOverflowThreshold RoundedPowerZeroThreshold RoundedPowerPublication
axioms RoundedPowerKernelBridge DecimalPower RoundedPowerKernelBridge
axioms RoundedPowerLinked RoundedPowerLinked
axioms PowerAccountResults PowerAccountResults
axioms PreparedInput InputCapacity InputLookup InputRow PreparedInputCalls InputValue
axioms SlotHasherReturns SlotHasherReturns
axioms IterationCursor IterationNumber IterationCursor
axioms IterationRejection IterationRejection
axioms PowerCompletion PowerDiagnostics PowerCompletion
axioms OutcomeDelivery OutcomeProjection OutcomeDelivery
axioms OrderingResult OrderingChecks
axioms EqualityDispatch EqualityDispatch
axioms PowerLoop PowerBinary PowerCharge PowerPass PowerLoop
axioms BinaryNumbers BinaryArithmetic BinaryNumbers
axioms ScalarDivision ScalarDivision
axioms ScalarModulo ScalarModulo
axioms ScalarRound ScalarRound
axioms ScalarSingle ScalarSingle
axioms BinaryText BinaryText
axioms TranscendentalInputs TranscendentalInputs
axioms PowerAccountSpend PowerAccountSpend
axioms PowerAccountCaller PowerAccountCaller
axioms PowerBudgetInputs PowerBudgetInputs
axioms PowerScaleInputs PowerScaleInputs
axioms PowerBudgetOperation PowerBudgetOperation
axioms DecimalPowerTable DecimalPowerTable
axioms LimbDigitCount LimbDigitCount
axioms WriterCapture WriterCapture
axioms ExpLogShared ExpLogShared
axioms WordDivisionProjection WordDivisionProjection
axioms WordDivisionDiscard WordDivisionDiscard
axioms Identifier Identifier
axioms TranscendentalEquality TranscendentalEquality
axioms TranscendentalCaller TranscendentalCaller
axioms RootStorage RootStorage
axioms TranscendentalStorage TranscendentalStorage
axioms RepeatedSample RepeatedSample
axioms WordDivisionAgreement WordDivisionAgreement
axioms WordDivisionCallers WordDivisionCallers
axioms WordDivisionArithmetic WordDivisionArithmetic
axioms ExactProductPremiseModel ExactProductPremiseModel
axioms NormalizeLeafPremiseModel NormalizeLeafPremiseModel
axioms SampleRatioLeafPremiseModel SampleRatioLeafPremiseModel
axioms ExpLogAccuracyProof ExpLogRationalIrrationality ExpLogAccuracyProof ExpLogRepresentationIndependence
axioms ExpLogLimbMultiplication ExpLogLimbMultiplication
axioms ExpLogScalarKernels ExpLogScalarPremises ExpLogScalarKernels
axioms ExpLogScalarPremiseModel ExpLogScalarPremiseModel
axioms DivisionProof DivisionProofAxioms DivisionCorePremises DivisionIndependentTarget
axioms DecimalNormalization TrailingZeroWords TrailingZeroRemainder TrailingZeroKernel TrailingZeroPadding NormalizeModel \
    NormalizeOuter NormalizeStorage \
    NormalizeTerminal NormalizeComplete NormalizeTrimLink NormalizeScaleLink \
    NormalizeProof
axioms NormalizePremiseWitness NormalizePremiseWitness
axioms NormalizeExternalModel NormalizeExternalScale NormalizeWideExternalModel LocalNormalizationAndDivisionContracts
axioms NormalizeWideStorage NormalizeDivisionReference/NormalizeWideRefusal NormalizeDivisionReference/NormalizeWideContract
axioms NormalizeExtracted NormalizeExtractedBridge NormalizeResultCorrespondence NormalizeInstances
axioms ExactArithmeticWithNormalization PaddingRemoval NormalizeArithmeticContract ExactArithmeticScale NormalizeArithmeticPrimitives ExactArithmeticStd ExactArithmeticWithNormalization
axioms ExactArithmeticPremiseWitness ExactArithmeticPremiseWitness
axioms TryFromPayload ExactArithmeticTryFromPayload DivisionTryFromPayload NormalizeDivisionReference/DivisionTryFromPayload
axioms NormalizeDivisionRepairTies NormalizeDivisionReference/DivisionCombine NormalizeDivisionReference/DivisionMultiply \
    NormalizeDivisionReference/DivisionExchange
axioms DivisionExtractedWordProof DivisionArithmeticScale DivisionExtractedWords/DivisionExtractedWordProof
axioms DivisionPremiseWitness DivisionPremiseWitness
axioms ModuloExtractedWordProof ModuloExtractedWords/ModuloExtractedWordProof
axioms ModuloRemainingPremiseWitness ModuloExtractedWords/ModuloRemainingPremiseWitness
axioms QuantizeExtractedWordProof QuantizeExtractedWords/QuantizeExtractedWordProof
axioms DivisionRelations DivisionRelationAxioms
axioms DivisionNormalizeCanonical DivisionNormalizeCanonical
axioms DivisionQuantumModel DivisionQuantumPrimitiveContracts DivisionLimbQuotientNarrow \
    DivisionQuantumModelNarrow
axioms Boundary BoundaryCallerPremises BoundaryPowerPremises BoundaryPremiseModels BoundaryProof BoundaryPowerProof
cat "$out/AxiomsNumberComparison.txt"
checked_targets="$out/operation-targets.txt"
statement_reports="$out/statement-reports.txt"
bundle_list="$out/bundles.list"
bundle() {
    local stem="$1" checker="$2" mode=
    shift 2
    if [[ "$1" != -- ]]; then mode="$1"; shift; fi
    [[ "$1" == -- ]] || fail "Malformed bundle: $stem"
    shift
    local -a modules=()
    while [[ "$#" -gt 0 && "$1" != -- ]]; do modules+=("$1"); shift; done
    [[ "${#modules[@]}" -gt 0 && "$#" -gt 1 ]] || fail "Missing modules or theorem names: $stem"
    shift
    printf '%s\t%s\t%s\t\t\t%s\t%s\n' "$stem" "$checker" "$mode" "${modules[*]}" "$*" >>"$bundle_list" ||
        fail 'Cannot register a bundle'
}
check_bundles() {
    [[ -s "$bundle_list" ]] || fail 'No bundle is registered'
    python3 -B "$here/lean-checks.py" kernel --store "$store" --out "$out" --jobs "$jobs" \
        --identity "$identity" --here "$here" --lean-commit "$LEAN_COMMIT" --list "$bundle_list" \
        --ledger "$checked_targets" || fail 'Independent kernel check failed'
    python3 -B "$here/check-trusted-paths.py" modules "$bundle_list" "$out" "$statement_reports" \
        >"$out/statement-modules.list" || fail 'Cannot write the statement reports'
    [[ ! -s "$out/statement-modules.list" ]] || compile_modules "$out/statement-modules.list"
    : >"$bundle_list" || fail 'Cannot clear the registered bundles'
}
# The exported declarations are what the compiled modules record, whatever
# elaboration produced them.
bundle final check-final-export.py -- FinalStatementTypes FinalStatements -- Feelite.FinalStatements.numberCompare@order.Kernel@equality.Kernel@extrema.Kernel \
    Feelite.FinalStatements.numberPremisesJointlySatisfiable
bundle order-final check-statement-exports.py --numeric-order -- DecimalOrderProof -- Feelite.DecimalOrder.ordering_result@order.Boundary Feelite.DecimalOrder.null_ordering@order.Boundary \
    Feelite.DecimalOrder.scalar_equality Feelite.DecimalOrder.null_equality
bundle parse-final check-statement-exports.py --comparison-parser -- ComparisonParseProof -- Feelite.ComparisonParse.satisfiable Feelite.ComparisonParse.fixtures_exist \
    Feelite.ComparisonParse.comparison_action Feelite.ComparisonParse.end_action Feelite.ComparisonParse.leaf_result \
    Feelite.ComparisonParse.comparison_node Feelite.ComparisonParse.depth_error Feelite.ComparisonParse.host_comparison
bundle eq-final check-statement-exports.py --equality-operands -- EqualityOperandProof -- Feelite.EqualityOperand.satisfiable Feelite.EqualityOperand.accepted \
    Feelite.EqualityOperand.rejected Feelite.EqualityOperand.number_result Feelite.EqualityOperand.null_result
bundle integer-projection-final check-integer-projection-export.py -- IntegerProjectionFixedI64 IntegerProjectionIntegerParity IntegerProjectionBoundedIntegerEndpoint -- Feelite.IntegerProjectionProofs.fixedI64_holds \
    Feelite.IntegerProjectionProofs.integerParity_holds Feelite.IntegerProjectionProofs.iterationEndpoint_holds \
    Feelite.IntegerProjectionPremises.premisesJointlySatisfiable
bundle public-classification-final check-public-classification-export.py -- PublicClassificationProof PublicClassificationWriter -- classifyNumber_holds fromExact_holds \
    Feelite.PublicClassificationWriter.split_digits Feelite.PublicClassificationWriter.writer_digits \
    Feelite.PublicClassificationWriter.writerPremisesJointlySatisfiable \
    Feelite.PublicClassificationPremises.premisesJointlySatisfiable
bundle decimal-text-rendering-final check-decimal-text-rendering-export.py -- DecimalTextRenderingProof -- Feelite.DecimalTextRenderingProof.stored_holds Feelite.DecimalTextRenderingProof.full_holds \
    Feelite.DecimalTextRenderingProof.byteExact_holds Feelite.DecimalTextRenderingProof.representation_holds \
    Feelite.DecimalTextRenderingPremises.premisesJointlySatisfiable
bundle construction-final check-decimal-text-rendering-export.py --construction -- NumberConstructionProof -- Feelite.NumberConstructionProof.integers_holds@literals.Kernel \
    Feelite.NumberConstructionProof.fixed_holds Feelite.NumberConstructionProof.parsed_holds@literals.Kernel \
    Feelite.NumberInputs.literalBounds Feelite.NumberConstructionProof.literal_holds \
    Feelite.NumberConstructionProof.prefixText_holds Feelite.NumberConstructionProof.signs_holds \
    Feelite.NumberConstructionProof.outputs_holds \
    Feelite.NumberConstructionProof.jointlySatisfiable_holds
bundle quantization-final check-quantization-export.py -- QuantizeExtractedWords.QuantizeExtractedWordProof -- quantizeFixed_holds \
    Feelite.DecimalQuantizationPremises.premisesJointlySatisfiable
bundle modulo-final check-modulo-export.py -- FixedDecimalModuloProof -- decimalModulo_holds decimalModuloCohort_holds \
    Feelite.DecimalModuloPremises.premisesJointlySatisfiable
bundle exact-arithmetic-final check-statement-exports.py -- ExactDecimalArithmeticProof ExactArithmeticWithNormalization ExactArithmeticPremiseWitness -- \
    Feelite.ExactDecimalArithmeticProof.arithmetic_holds Feelite.ExactDecimalArithmeticProof.independent_holds \
    Feelite.ExactDecimalArithmeticProof.canonical_holds Feelite.ExactDecimalArithmeticProof.success_holds \
    Feelite.ExactDecimalArithmeticProof.representation_holds Feelite.ExactDecimalArithmeticPremises.premisesJointlySatisfiable \
    Feelite.ExactArithmeticWithNormalization.arithmetic Feelite.ExactArithmeticWithNormalization.independent \
    Feelite.ExactArithmeticWithNormalization.canonical Feelite.ExactArithmeticWithNormalization.success \
    Feelite.ExactArithmeticWithNormalization.representation Feelite.ExactArithmeticPremiseWitness.premisesJointlySatisfiable
bundle prefix-final check-statement-exports.py --power-prefix -- PowerPrefixMultiplyProof -- Feelite.PowerPrefixMultiply.multiply_prefix_correct
bundle bound-increment-final check-statement-exports.py --bound-increment -- BoundIncrementProof -- Feelite.BoundIncrementProof.increment_correct
bundle exp-log-kernels check-statement-exports.py --exp-log-kernels -- ExpLogKernelDischargedPremises ExpLogKernelPremiseModel -- \
    Feelite.ExpLogKernelDischargedPremises.expKernelContractWithProvedWordDivision \
    Feelite.ExpLogKernelDischargedPremises.logKernelContractWithProvedWordDivision \
    Feelite.ExpLogKernelPremiseModel.premises_iff Feelite.ExpLogKernelPremiseModel.satisfiable
bundle exp-log-digits check-statement-exports.py --exp-log-digits -- ExpLogKernelDigitCount -- \
    Feelite.ExpLogKernelDigitCount.logKernelContractWithProvedDigits
bundle exp-log-contracts check-statement-exports.py --exp-log-contracts -- ExpLogAccuracyProof ExpLogRepresentationIndependence -- \
    Feelite.ExpLogAccuracyProof.expKernelContract Feelite.ExpLogAccuracyProof.logKernelContract \
    Feelite.ExpLogRepresentationIndependence.expSame Feelite.ExpLogRepresentationIndependence.logSame
cat >"$out/ExpLogRationalIrrationalityTypes.lean" <<'LEAN'
import ExpLogRationalIrrationality

namespace Feelite.ExpLogRationalIrrationalityTypes

def Exp : Prop := ∀ q : ℚ, q ≠ 0 → Irrational (Real.exp q)
def Log : Prop := ∀ q : ℚ, 0 < q → q ≠ 1 → Irrational (Real.log q)

end Feelite.ExpLogRationalIrrationalityTypes
LEAN
printf '%s\t%s\n' "$out" ExpLogRationalIrrationalityTypes >"$out/modules-third.list" || fail 'Cannot register a module'
compile_modules "$out/modules-third.list"
bundle exp-log-irrationality check-statement-exports.py --exp-log-irrationality -- ExpLogRationalIrrationalityTypes -- Feelite.ExpLogRationalIrrationalityTypes.Exp Feelite.ExpLogRationalIrrationalityTypes.Log \
    Feelite.ExpLogRationalIrrationality.irrational_exp_rat Feelite.ExpLogRationalIrrationality.irrational_log_rat
bundle lg-final check-statement-exports.py --log-intervals -- LogSeriesBoundsGrid LogSeriesBoundsSeries -- Feelite.LogSeriesBounds.grid_correct \
    Feelite.LogSeriesBounds.log_series Feelite.LogSeriesBounds.exp_series
bundle band-final check-statement-exports.py --sum-bands -- SeparatedSumBandProof -- Feelite.SeparatedSumBand.pair_correct Feelite.SeparatedSumBand.dominant \
    Feelite.SeparatedSumBand.bands_correct
bundle factor-final check-statement-exports.py --product-factors -- ProductDecimalFactorsProof -- Feelite.ProductDecimalFactors.satisfiable Feelite.ProductDecimalFactors.split_correct \
    Feelite.ProductDecimalFactors.product_correct
bundle align-final check-statement-exports.py --sum-alignment -- SumDecimalAlignmentProof -- Feelite.SumDecimalAlignment.steps Feelite.SumDecimalAlignment.shift Feelite.SumDecimalAlignment.exact_value \
    Feelite.SumDecimalAlignment.satisfiable Feelite.SumDecimalAlignment.scaling Feelite.SumDecimalAlignment.statement
bundle acc-final check-statement-exports.py --signed-sum -- SignedSumAccumulatorProof -- Feelite.SignedSumAccumulator.lexical Feelite.SignedSumAccumulator.satisfiable Feelite.SignedSumAccumulator.ordering \
    Feelite.SignedSumAccumulator.aligned Feelite.SignedSumAccumulator.statement
bundle root-final check-statement-exports.py --restoring-root -- RestoringSquareRootProof -- Feelite.RestoringSquareRoot.satisfiable Feelite.RestoringSquareRoot.restoring_correct
bundle pack-final check-statement-exports.py --root-storage -- SquareRootResultStorageProof -- Feelite.SquareRootResultStorage.satisfiable Feelite.SquareRootResultStorage.statement
bundle grid-final check-statement-exports.py --root-scale -- SquareRootScaleGridProof -- Feelite.SquareRootScaleGrid.satisfiable Feelite.SquareRootScaleGrid.zero Feelite.SquareRootScaleGrid.count \
    Feelite.SquareRootScaleGrid.tiny
bundle mean-final check-statement-exports.py --aggregate-digits -- AggregateDigitStreamProof -- Feelite.AggregateDigitStream.satisfiable Feelite.AggregateDigitStream.digit_correct \
    Feelite.AggregateDigitStream.append_correct Feelite.AggregateDigitStream.stream_correct Feelite.AggregateDigitStream.overflow_correct
bundle drop-final check-statement-exports.py --aggregate-downshift -- AggregateDecimalDownshiftProof -- Feelite.AggregateDecimalDownshift.satisfiable Feelite.AggregateDecimalDownshift.midpoint Feelite.AggregateDecimalDownshift.nearest \
    Feelite.AggregateDecimalDownshift.discard Feelite.AggregateDecimalDownshift.statement
bundle grow-final check-statement-exports.py --aggregate-expansion -- AggregateDecimalExpansionProof -- Feelite.AggregateDecimalExpansion.expand Feelite.AggregateDecimalExpansion.termination Feelite.AggregateDecimalExpansion.first \
    Feelite.AggregateDecimalExpansion.choice Feelite.AggregateDecimalExpansion.carry Feelite.AggregateDecimalExpansion.reject \
    Feelite.AggregateDecimalExpansion.statement Feelite.AggregateDigitStream.satisfiable
bundle rootmid-final check-statement-exports.py --root-midpoint -- SquareRootMidpointProof -- Feelite.SquareRootMidpoint.satisfiable Feelite.SquareRootMidpoint.ready Feelite.SquareRootMidpoint.direct \
    Feelite.SquareRootMidpoint.choice Feelite.SquareRootMidpoint.restore \
    Feelite.SquareRootMidpoint.statement
bundle lift-final check-statement-exports.py --root-storage-decision -- SquareRootStorageDecisionProof -- Feelite.SquareRootStorageDecision.satisfiable Feelite.SquareRootStorageDecision.geometry \
    Feelite.SquareRootStorageDecision.rounding Feelite.SquareRootStorageDecision.space \
    Feelite.SquareRootStorageDecision.storage Feelite.SquareRootStorageDecision.statement
bundle prep-final check-statement-exports.py --scaled-radicand -- ScaledRadicandProof -- Feelite.ScaledRadicand.satisfiable Feelite.ScaledRadicand.cut Feelite.ScaledRadicand.division \
    Feelite.ScaledRadicand.digits Feelite.ScaledRadicand.scale Feelite.ScaledRadicand.layout \
    Feelite.ScaledRadicand.domain Feelite.ScaledRadicand.preparation Feelite.ScaledRadicand.statement \
    Feelite.ScaledRadicand.division_positive Feelite.ScaledRadicand.prepared_steps \
    Feelite.ScaledRadicand.preparation_with_division
bundle qpath-final check-statement-exports.py --aggregate-quotient -- MeanQuotientProof -- Feelite.MeanQuotient.satisfiable Feelite.MeanQuotient.value Feelite.MeanQuotient.empty \
    Feelite.MeanQuotient.start Feelite.MeanQuotient.space Feelite.MeanQuotient.down \
    Feelite.MeanQuotient.up Feelite.MeanQuotient.refusal Feelite.MeanQuotient.statement \
    Feelite.MeanQuotient.start_positive Feelite.MeanQuotient.start_steps@mean.Kernel@sqrt.Kernel@stddev.Kernel
bundle run-final check-statement-exports.py --aggregate-run -- MeanQuotientRunProof MeanQuotientRunModel -- Feelite.MeanQuotientRun.statement \
    Feelite.MeanQuotientRunModel.satisfiable
bundle moment-final check-statement-exports.py --sample-variance -- SampleVarianceMomentProof -- Feelite.SampleVarianceMoment.satisfiable Feelite.SampleVarianceMoment.basis Feelite.SampleVarianceMoment.denominator \
    Feelite.SampleVarianceMoment.measure Feelite.SampleVarianceMoment.row Feelite.SampleVarianceMoment.profile \
    Feelite.SampleVarianceMoment.pair_identity Feelite.SampleVarianceMoment.fold_correct Feelite.SampleVarianceMoment.exact_moments \
    Feelite.SampleVarianceMoment.bounds Feelite.SampleVarianceMoment.encoding Feelite.SampleVarianceMoment.ready Feelite.SampleVarianceMoment.statement \
    Feelite.SampleVarianceMoment.ready_with_division
bundle fold-final check-statement-exports.py --sum-fold -- SumBandFoldProof -- Feelite.SumBandFold.satisfiable Feelite.SumBandFold.borrow Feelite.SumBandFold.plan \
    Feelite.SumBandFold.size Feelite.SumBandFold.growth Feelite.SumBandFold.merge \
    Feelite.SumBandFold.progress Feelite.SumBandFold.fold_correct Feelite.SumBandFold.finish \
    Feelite.SumBandFold.statement
bundle groups-final check-statement-exports.py --sum-groups -- SumGroupsProof -- Feelite.SumGroups.satisfiable Feelite.SumGroups.padding Feelite.SumGroups.convert \
    Feelite.SumGroups.order Feelite.SumGroups.terms_correct Feelite.SumGroups.pair_inputs \
    Feelite.SumGroups.partition Feelite.SumGroups.trace Feelite.SumGroups.origin \
    Feelite.SumGroups.run Feelite.SumGroups.outputs Feelite.SumGroups.sum \
    Feelite.SumGroups.separate Feelite.SumGroups.statement
bundle span-final check-statement-exports.py --sum-rejection -- SumSpanRejectionProof -- Feelite.SumSpanRejection.satisfiable Feelite.SumSpanRejection.impossible Feelite.SumSpanRejection.gap \
    Feelite.SumSpanRejection.lower Feelite.SumSpanRejection.decision Feelite.SumSpanRejection.pair \
    Feelite.SumSpanRejection.small Feelite.SumSpanRejection.lead Feelite.SumSpanRejection.dominance \
    Feelite.SumSpanRejection.wide_call Feelite.SumSpanRejection.statement
bundle across-final check-statement-exports.py --sum-merge -- SumAcrossBandsProof -- Feelite.SumAcrossBands.satisfiable Feelite.SumAcrossBands.capacity Feelite.SumAcrossBands.inputs \
    Feelite.SumAcrossBands.plan Feelite.SumAcrossBands.edge Feelite.SumAcrossBands.progress \
    Feelite.SumAcrossBands.chain Feelite.SumAcrossBands.run Feelite.SumAcrossBands.start \
    Feelite.SumAcrossBands.statement
bundle division-final check-division-export.py -- DivisionRegisteredProof DivisionNormalizeCanonical DivisionRelations -- divideFixed_holds divideFixedCohort_holds \
    Feelite.DivisionEquiv.divisionWithRoundingRange_iff_targetFor Feelite.DivisionEquiv.cohortTarget_iff_cohortTargetFor \
    divideFixedIndependent_holds Feelite.DivisionCorePremises.premisesJointlySatisfiable \
    Feelite.DivisionNormalizeCanonical.canonical_unique \
    Feelite.DivisionNormalizeCanonical.normalizePremise_of_singleRun \
    Feelite.DivisionNormalizeCanonical.product_normalize_premise \
    Feelite.DivisionNormalizeCanonical.divideFixed_from_singleRun \
    Feelite.DivisionNormalizeCanonical.canonical_zero \
    Feelite.DivisionNormalizeCanonical.canonical_saturated_ten
bundle boundary-final check-statement-exports.py --evaluator-boundary -- BoundaryProof BoundaryPowerProof BoundaryPremiseModels DecimalArithmetic -- Feelite.DecimalArithmetic.public_arithmetic \
    Feelite.BoundaryProof.arithmetic_holds \
    Feelite.BoundaryProof.division_holds Feelite.BoundaryProof.modulo_holds \
    Feelite.BoundaryProof.round_holds Feelite.BoundaryProof.parity_holds \
    Feelite.BoundaryProof.operator_holds Feelite.BoundaryProof.endpoint_holds \
    Feelite.BoundaryProof.exponent_holds Feelite.BoundaryProof.scale_holds@rounding.Boundary \
    Feelite.BoundaryProof.power_holds Feelite.BoundaryProof.finish_holds \
    Feelite.BoundaryProof.kind_holds@division.Boundary \
    Feelite.BoundaryPowerPremises.powerPremiseSatisfiable \
    Feelite.BoundaryPremiseModels.powerContracts_instance \
    Feelite.BoundaryPremiseModels.powerJointlySatisfiable \
    Feelite.BoundaryCallerPremises.exponentPremisesJointlySatisfiable \
    Feelite.BoundaryCallerPremises.scalePremisesJointlySatisfiable \
    Feelite.BoundaryPremiseModels.operatorContracts_instance \
    Feelite.BoundaryPremiseModels.operatorPremisesJointlySatisfiable \
    Feelite.BoundaryPremiseModels.roundPremisesJointlySatisfiable \
    Feelite.BoundaryPremiseModels.exponentContracts_instance \
    Feelite.BoundaryPremiseModels.exponentJointlySatisfiable \
    Feelite.BoundaryPremiseModels.moduloPremisesJointlySatisfiable
check_composition_from() {
    local stem="$1" report="$2" module="$3"
    shift 3
    [[ "$#" -gt 0 ]] || fail "Missing theorem names: $stem"
    printf '%s\tcheck-composition-export.py\t\t%s\t%s\t%s\t%s\n' "$stem" "$here/Axioms$report.txt" \
        "composition/$report.json" "$module" "$*" >>"$bundle_list" || fail 'Cannot register a bundle'
}
check_composition() {
    local module="$1" report="$2"
    shift 2
    check_composition_from "$module" "$report" "$module" "$@"
}
axioms StoragePremiseWitness StoragePremiseWitness
check_composition StoragePremiseWitness StoragePremiseWitness \
    Feelite.StoragePremiseWitness.wideReads_iff \
    Feelite.StoragePremiseWitness.wideCopyValue_iff \
    Feelite.StoragePremiseWitness.wideNewValue_iff \
    Feelite.StoragePremiseWitness.wideGetMut_iff \
    Feelite.StoragePremiseWitness.storeValue_iff \
    Feelite.StoragePremiseWitness.cloneReturns_iff \
    Feelite.StoragePremiseWitness.newReturns_iff \
    Feelite.StoragePremiseWitness.storeReturns_iff \
    Feelite.StoragePremiseWitness.storeReturnsFor_iff \
    Feelite.StoragePremiseWitness.reusable_iff \
    Feelite.StoragePremiseWitness.storeReturnsAt_iff \
    Feelite.StoragePremiseWitness.publicationReturns_iff \
    Feelite.StoragePremiseWitness.publicationReturnsFor_iff \
    Feelite.StoragePremiseWitness.operandSearch_iff \
    Feelite.StoragePremiseWitness.medianOperandSearch_iff \
    Feelite.StoragePremiseWitness.i64ToI32_iff \
    Feelite.StoragePremiseWitness.storageBranch_iff \
    Feelite.StoragePremiseWitness.storageFromResidual_iff \
    Feelite.StoragePremiseWitness.okOrElse_iff \
    Feelite.StoragePremiseWitness.bitWidth_iff \
    Feelite.StoragePremiseWitness.fromU32_iff \
    Feelite.StoragePremiseWitness.trailingZeros_iff \
    Feelite.StoragePremiseWitness.first_iff \
    Feelite.StoragePremiseWitness.unsignedAbs_iff \
    Feelite.StoragePremiseWitness.workspaceFirstMut_iff \
    Feelite.StoragePremiseWitness.firstMut_iff \
    Feelite.StoragePremiseWitness.satisfiable
axioms ProductIteratorWitness ProductIteratorWitness
check_composition ProductIteratorWitness ProductIteratorWitness \
    Feelite.ProductIteratorWitness.iteratorContracts_iff \
    Feelite.ProductIteratorWitness.satisfiable
axioms PreparedInputPremiseWitness PreparedInputPremiseWitness
check_composition PreparedInputPremiseWitness PreparedInputPremiseWitness \
    Feelite.PreparedInputPremiseWitness.arcClone_iff \
    Feelite.PreparedInputPremiseWitness.satisfiable
axioms IterationPremiseWitness IterationPremiseWitness
check_composition IterationPremiseWitness IterationPremiseWitness \
    Feelite.IterationPremiseWitness.wideReads_iff \
    Feelite.IterationPremiseWitness.unsignedAbs_iff \
    Feelite.IterationPremiseWitness.endpointSearch_iff \
    Feelite.IterationPremiseWitness.endpointMapOr_iff \
    Feelite.IterationPremiseWitness.satisfiable
axioms OrderPremiseWitness OrderPremiseWitness
check_composition OrderPremiseWitness OrderPremiseWitness \
    Feelite.OrderPremiseWitness.wideReads_iff \
    Feelite.OrderPremiseWitness.satisfiable
axioms MeanKernelModel MeanKernelModel
check_composition MeanKernelModel MeanKernelModel \
    Feelite.MeanKernelModel.satisfiable \
    Feelite.MeanKernelModel.satisfiable_with_view
axioms MeanScratchPremiseWitness MeanScratchPremiseWitness
check_composition MeanScratchPremiseWitness MeanScratchPremiseWitness \
    Feelite.MeanScratchPremiseWitness.scratch_iff \
    Feelite.MeanScratchPremiseWitness.satisfiable
check_composition RenderCharge RenderCharge Feelite.RenderCharge.nested@text.Dispatch
check_composition RenderDispatch RenderDispatch Feelite.RenderDispatch.arguments@text.Dispatch
check_composition JsonPublic JsonPublic Feelite.JsonPublic.encodeNumber@text.Dispatch Feelite.JsonPublic.output_bound
check_composition JsonNested JsonNested Feelite.JsonUnicode.string Feelite.JsonNested.encoders@text.Dispatch
check_composition RenderValue RenderValue \
    Feelite.RenderText.write Feelite.RenderText.number Feelite.RenderValue.number@text.Dispatch
check_composition IntegerValues IntegerValues \
    Feelite.IntegerValues.signed@literals.Dispatch Feelite.IntegerValues.count@literals.Dispatch
check_composition LimbOperation LimbOperation \
    Feelite.LimbOperation.selection Feelite.LimbOperation.slice Feelite.LimbOperation.array
check_composition IntegerProjectionEndpointAgreement IntegerProjectionEndpointAgreement \
    Feelite.IntegerProjectionEndpointAgreement.result@indices.Kernel Feelite.IntegerProjectionEndpointAgreement.independent
check_composition DivisionPremiseWitness DivisionPremiseWitness \
    Feelite.DivisionPremiseWitness.premisesJointlySatisfiable \
    Feelite.DivisionPremiseWitness.preservesExactlyResidualFields \
    Feelite.DivisionExtractedWordProof.divide Feelite.DivisionExtractedWordProof.cohort Feelite.DivisionExtractedWordProof.independentTarget \
    Feelite.DivisionExtractedWordProof.divide_with_exchange
check_composition ContextEquality ContextEquality \
    Feelite.ContextComparison.compare_first_failure Feelite.ContextComparison.compare_equal_iff \
    Feelite.ContextComparison.replay_exact Feelite.ContextComparison.compare_exact \
    Feelite.ContextComparison.terminal_does_not_visit_siblings Feelite.ContextKeys.byte_compare_eq_scalar \
    Feelite.ContextKeys.byte_equal_iff Feelite.ContextKeys.matching_names_none \
    Feelite.ContextKeys.matching_names_iff Feelite.ContextKeys.matching_names_order_independent \
    Feelite.ContextKeys.align_complete Feelite.ContextKeys.align_order_independent \
    Feelite.ContextEquality.context_event_order Feelite.ContextEquality.context_equal_verdict \
    Feelite.ContextEquality.context_inequality_view Feelite.ContextEquality.context_pair_identity \
    Feelite.ContextEquality.context_mismatch_trace Feelite.ContextEquality.context_children_trace \
    Feelite.ContextEquality.context_first_stop Feelite.ContextEquality.context_all_equal \
    Feelite.ContextEquality.context_order_independent Feelite.ContextEquality.list_equal_lengths_trace \
    Feelite.ContextEquality.list_zip_coverage Feelite.ContextEquality.root_rejection_no_comparison \
    Feelite.ContextEquality.scalar_null_and_guard
check_composition DistinctRepresentatives DistinctRepresentatives \
    Feelite.DistinctRows.first_index_iff Feelite.DistinctRows.preserves_input_order \
    Feelite.DistinctRows.indexed_correct Feelite.DistinctRows.index_membership \
    Feelite.DistinctOrder.ticks_equal_after_alignment Feelite.DistinctOrder.ticks_lt_after_alignment \
    Feelite.DistinctOrder.context_same_after_sort Feelite.DistinctOrder.context_identity_iff \
    Feelite.DistinctOrder.perm_usage Feelite.DistinctOrder.ticks_shift Feelite.DistinctOrder.distinct_from_order \
    Feelite.DistinctOrder.ident_equivalence Feelite.DistinctOrder.deep_eq \
    Feelite.DistinctOrder.forest_standard_lex Feelite.DistinctOrder.equal_usage \
    Feelite.DistinctOrder.index_equal_iff Feelite.DistinctOrder.totality Feelite.DistinctOrder.antisymm \
    Feelite.DistinctOrder.strict_asymm Feelite.DistinctOrder.strict_trans \
    Feelite.DistinctTraversal.matched_cursor_keeps_pairs Feelite.DistinctTraversal.descend_pair_order \
    Feelite.DistinctTraversal.first_mismatch Feelite.DistinctTraversal.index_size_short_circuits \
    Feelite.DistinctTraversal.root_frame_bound Feelite.DistinctTraversal.length_mismatch_no_descent \
    Feelite.DistinctTraversal.keys_mismatch_no_descent Feelite.DistinctTraversal.step_commutes \
    Feelite.DistinctTraversal.step_decreases Feelite.DistinctTraversal.run_exact \
    Feelite.DistinctTraversal.builtin_exact Feelite.DistinctTraversal.index_exact \
    Feelite.DistinctTraversal.index_identity Feelite.DistinctTraversal.differing_root_short_circuits \
    Feelite.DistinctRepresentatives.equivalent_pair_keeps_first Feelite.DistinctRepresentatives.cmp_eq \
    Feelite.DistinctRepresentatives.cmp_total Feelite.DistinctRepresentatives.cmp_strict_trans \
    Feelite.DistinctRepresentatives.cmp_antisymm_classes Feelite.DistinctRepresentatives.select_iff \
    Feelite.DistinctRepresentatives.source_order Feelite.DistinctRepresentatives.one_original_for_each_class \
    Feelite.DistinctRepresentatives.evaluated Feelite.DistinctRepresentatives.null_argument \
    Feelite.DistinctRepresentatives.context_key_reorder
check_composition DistinctScalars DistinctScalars \
    Feelite.DistinctScalars.numeric Feelite.DistinctScalars.ticks Feelite.DistinctScalars.index_number \
    Feelite.DistinctScalars.numeric_identity Feelite.DistinctScalars.booleans Feelite.DistinctScalars.text
check_composition BandMerge BandMerge Feelite.BandMerge.band_count Feelite.BandMerge.two
check_composition ExpandedSum ExpandedSum Feelite.ExpandedSum.evaluate
check_composition ExactSum ExactSum Feelite.ExactSum.paths Feelite.ExactSum.kernel \
    Feelite.ExactSum.kernelFromWords@sum.Kernel
check_composition NearestRoot NearestRoot \
    Feelite.NearestRoot.nearest_same_rational Feelite.NearestRoot.exists_nearest \
    Feelite.NearestRoot.deviation Feelite.NearestRoot.sqrt
check_composition BandFolding BandFolding Feelite.BandFolding.exact_sum
check_composition DecimalStoredNumber DecimalStoredNumber \
    Feelite.DecimalStoredNumber.count_iff Feelite.DecimalStoredNumber.storage
check_composition PublicAggregates PublicAggregates \
    Feelite.PublicAggregates.at_most_two Feelite.PublicAggregates.significant_digits \
    Feelite.PublicAggregates.three_or_more Feelite.PublicAggregates.restored
check_composition PublicSum PublicSum \
    Feelite.PublicSum.grid Feelite.PublicSum.criteria Feelite.PublicSum.one_band \
    Feelite.PublicSum.outcomes Feelite.PublicSum.seven_needed
check_composition AggregateTerms AggregateTerms \
    Feelite.AggregateTerms.reads_possible Feelite.AggregateTerms.sort_possible Feelite.AggregateTerms.sort_exponents \
    Feelite.AggregateTerms.prepare Feelite.AggregateTerms.aggregate
check_composition MedianOrder MedianOrder \
    Feelite.MedianOrder.comparison Feelite.MedianOrder.ordered_iff Feelite.MedianOrder.possible \
    Feelite.MedianOrder.central Feelite.MedianOrder.even_terms
check_composition MeanFromWords MeanFromWords \
    Feelite.MeanFromWords.calculate@mean.Kernel Feelite.MeanFromWords.even_terms@mean.Kernel
check_composition ArithmeticPrecision ArithmeticPrecision \
    Feelite.DecimalStorage.Fits.widen Feelite.DecimalStorage.add_bounded \
    Feelite.DecimalStorage.mul_bounded Feelite.ArithmeticPrecision.excess \
    Feelite.ArithmeticPrecision.simultaneous Feelite.ArithmeticPrecision.all_iff \
    Feelite.ArithmeticPrecision.overflows Feelite.ArithmeticPrecision.calls_iff
check_composition MeanPrecision MeanPrecision \
    Feelite.DecimalMean.sum_bound Feelite.MeanPrecision.pair \
    Feelite.MeanPrecision.rounded_exists Feelite.MeanPrecision.mathematical_iff \
    Feelite.MeanPrecision.outside Feelite.MeanPrecision.mean_iff \
    Feelite.MeanPrecision.median_outside Feelite.MeanPrecision.median_iff
check_composition FinitePrecision FinitePrecision \
    Feelite.FinitePrecision.shorten Feelite.FinitePrecision.bounded \
    Feelite.FinitePrecision.power_of_two
check_composition RemainderPrecision RemainderPrecision \
    Feelite.DecimalDivision.coefficient_of_storable Feelite.DecimalDivision.remainder_bounded \
    Feelite.ArithmeticPrecision.Excess.storage Feelite.RemainderPrecision.pair \
    Feelite.RemainderPrecision.all_iff Feelite.RemainderPrecision.overflow \
    Feelite.RemainderPrecision.calls_iff
check_composition DivisionPrecision DivisionPrecision \
    Feelite.DecimalDivision.scaled_bound Feelite.DecimalDivision.directed_fits \
    Feelite.DivisionPrecision.quotient_exists Feelite.DivisionPrecision.bounded \
    Feelite.DivisionPrecision.rounded_pair Feelite.DivisionPrecision.directed_pair \
    Feelite.DivisionPrecision.counterexample Feelite.DivisionPrecision.all_iff \
    Feelite.DivisionPrecision.returns Feelite.DivisionPrecision.overflow \
    Feelite.DivisionPrecision.calls_iff
check_composition RoundedPowerRepresentation RoundedPowerRepresentation \
    Feelite.PowerOperation.operate_representation_agreement Feelite.PowerOperation.returned_number_publication_equiv
check_composition DeviationPrecision DeviationPrecision \
    Feelite.DeviationPrecision.bounded Feelite.DeviationPrecision.criterion \
    Feelite.DeviationPrecision.candidate_bound Feelite.DeviationPrecision.safe \
    Feelite.DeviationPrecision.candidates Feelite.DeviationPrecision.sample \
    Feelite.DeviationPrecision.forced Feelite.DeviationPrecision.inputs \
    Feelite.DeviationPrecision.fits_pair Feelite.DeviationPrecision.scaled_pair \
    Feelite.DeviationPrecision.window_iff Feelite.DeviationPrecision.overflow \
    Feelite.DeviationPrecision.calls_iff
check_composition AggregatePrecision AggregatePrecision \
    Feelite.DecimalStorage.nines Feelite.DecimalStorage.mul_digits \
    Feelite.PublicAggregates.sum_returns Feelite.PublicAggregates.product_returns \
    Feelite.PublicAggregates.all_orders Feelite.AggregatePrecision.sum_bounded \
    Feelite.AggregatePrecision.product_bounded Feelite.AggregatePrecision.attained \
    Feelite.AggregatePrecision.sum_witness Feelite.AggregatePrecision.sum_iff \
    Feelite.AggregatePrecision.product_witness Feelite.AggregatePrecision.product_iff \
    Feelite.AggregatePrecision.sum_orders Feelite.AggregatePrecision.product_orders \
    Feelite.AggregatePrecision.sum_violation Feelite.AggregatePrecision.product_violation \
    Feelite.AggregatePrecision.sum_calls_iff Feelite.AggregatePrecision.product_calls_iff
check_composition QuantizePrecision QuantizePrecision \
    Feelite.DecimalQuantize.small_input Feelite.QuantizePrecision.bounded \
    Feelite.QuantizePrecision.outside Feelite.QuantizePrecision.all_iff \
    Feelite.QuantizePrecision.overflow Feelite.QuantizePrecision.calls_iff
check_composition VariancePreparation VariancePreparation \
    Feelite.VariancePreparation.collected Feelite.VariancePreparation.basis \
    Feelite.VariancePreparation.width_row Feelite.VariancePreparation.profile \
    Feelite.VariancePreparation.denominator_count Feelite.VariancePreparation.prepared \
    Feelite.VariancePreparation.sample Feelite.VariancePreparation.overflow \
    Feelite.VariancePreparation.calls_iff
check_composition PowerAggregatePremises PowerAggregatePremises \
    Feelite.PowerAggregatePremises.rPositionModel_rightmost Feelite.PowerAggregatePremises.sharedMapOr_is_index_plus_one \
    Feelite.PowerAggregatePremises.sharedFirst_preserves_tail Feelite.PowerAggregatePremises.common_power_aggregate_models
check_composition LinkedArithmetic LinkedArithmetic \
    Feelite.BoundaryArithmeticProof.core_eq Feelite.BoundaryArithmeticProof.with_kernel_holds \
    Feelite.LinkedArithmetic.Primitives.remaining Feelite.LinkedArithmetic.primitives_iff \
    Feelite.LinkedArithmetic.required Feelite.LinkedArithmetic.correct \
    Feelite.LinkedArithmetic.canonical Feelite.LinkedArithmetic.holds \
    Feelite.LinkedArithmetic.agrees Feelite.LinkedArithmetic.representation \
    Feelite.LinkedArithmetic.operator_eq Feelite.LinkedArithmetic.arithmetic \
    Feelite.LinkedArithmetic.operators Feelite.LinkedArithmetic.success_iff \
    Feelite.LinkedArithmetic.overflows Feelite.LinkedArithmetic.calls_iff \
    Feelite.LinkedArithmetic.value_call Feelite.LinkedArithmetic.division_call \
    Feelite.LinkedArithmetic.value_overflows
check_composition PowerNullDispatch PowerNullDispatch \
    Feelite.PowerOperation.operate_null_dispatch Feelite.PowerOperation.operate_null_representation_independent \
    Feelite.OperatorOperands.power_rejected Feelite.OperatorOperands.power_lists \
    Feelite.OperatorOperands.power_call Feelite.OperatorOperands.power_null \
    Feelite.OperatorOperands.power_null_independent
check_composition OperatorOperands OperatorOperands \
    Feelite.OperatorOperands.compatible_iff Feelite.OperatorOperands.lists \
    Feelite.OperatorOperands.projection Feelite.OperatorOperands.allowed \
    Feelite.OperatorOperands.mismatch_at Feelite.OperatorOperands.wrap_ok \
    Feelite.OperatorOperands.wrap_failed Feelite.OperatorOperands.symbol \
    Feelite.OperatorOperands.rejected Feelite.OperatorOperands.list_failure \
    Feelite.OperatorOperands.null_value Feelite.OperatorOperands.text_add \
    Feelite.OperatorOperands.numbers
check_composition CoefficientWriterAgreement CoefficientWriterAgreement \
    Feelite.PublicClassificationWriter.writer_iff Feelite.PublicClassificationWriter.unique \
    Feelite.PublicClassificationWriter.contract_iff Feelite.CoefficientWriterAgreement.writer_iff \
    Feelite.CoefficientWriterAgreement.writer_eq
check_composition CoefficientBlockWidth CoefficientBlockWidth \
    Feelite.CoefficientBlockWidth.split_width Feelite.CoefficientBlockWidth.block_width
check_composition DecimalDigitCount DecimalDigitCount \
    Feelite.DecimalDigitCount.first \
    Feelite.DecimalDigitCount.matches_iff Feelite.DecimalDigitCount.exact_iff \
    Feelite.DecimalDigitCount.sample \
    Feelite.DecimalDigitCount.calls_iff
check_composition PowerWriterClassification PowerWriterClassification \
    Feelite.PowerWriterClassification.model Feelite.PowerWriterClassification.core_iff \
    Feelite.PowerWriterClassification.writer_agreement_iff Feelite.PowerWriterClassification.arithmetic \
    Feelite.PowerWriterClassification.operation
check_composition MeanFinish MeanFinish \
    Feelite.MeanFinish.possible Feelite.MeanFinish.agrees \
    Feelite.MeanFinish.premises
check_composition MeanGrouping MeanGrouping \
    Feelite.MeanGrouping.alignment Feelite.MeanGrouping.grouping
check_composition AddToWords AddToWords \
    Feelite.AddToWords.correct
check_composition AddToSign AddToSign \
    Feelite.AddToSign.magnitude Feelite.AddToSign.combine
check_composition AggregateCalls AggregateCalls \
    Feelite.AggregateCalls.lower_eq Feelite.AggregateCalls.lookup \
    Feelite.AggregateCalls.central Feelite.AggregateCalls.contracts \
    Feelite.AggregateCalls.sum_mean Feelite.AggregateCalls.limits
check_composition LimbTraversal LimbTraversal \
    Feelite.LimbTraversal.traversal \
    Feelite.LimbTraversal.combined
check_composition SignedTraversal SignedTraversal \
    Feelite.SignedTraversal.loop_eq \
    Feelite.SignedTraversal.combine_eq \
    Feelite.SignedTraversal.slots \
    Feelite.SignedTraversal.access \
    Feelite.SignedTraversal.fromSlots@sum.Boundary@sum.Kernel@mean.Boundary \
    Feelite.SignedTraversal.additionFromSlots@sum.Kernel@mean.Boundary \
    Feelite.SignedTraversal.realizable \
    Feelite.SignedTraversal.traversal \
    Feelite.SignedTraversal.agrees@sum.Boundary@sum.Kernel@mean.Boundary \
    Feelite.SignedTraversal.addition@sum.Kernel@mean.Boundary \
    Feelite.SignedTraversal.same \
    Feelite.SignedTraversal.operations \
    Feelite.SignedTraversal.operationsFromWords@sum.Boundary@sum.Kernel@mean.Boundary \
    Feelite.SignedTraversal.accumulated
check_composition OrderedTraversal OrderedTraversal \
    Feelite.OrderedTraversal.loop_eq \
    Feelite.OrderedTraversal.combine_eq \
    Feelite.OrderedTraversal.slots \
    Feelite.OrderedTraversal.access \
    Feelite.OrderedTraversal.fromSlots@stddev.Boundary \
    Feelite.OrderedTraversal.realizable \
    Feelite.OrderedTraversal.traversal \
    Feelite.OrderedTraversal.result \
    Feelite.OrderedTraversal.supplies@stddev.Boundary
check_composition AddTo AddTo \
    Feelite.AddTo.stored Feelite.AddTo.combined \
    Feelite.AddTo.addition Feelite.AddTo.take \
    Feelite.AddTo.operations Feelite.AddTo.comparison
check_composition PublicDeviation PublicDeviation \
    Feelite.PublicDeviation.bounded Feelite.PublicDeviation.criterion Feelite.PublicDeviation.candidates \
    Feelite.PublicDeviation.sample Feelite.PublicDeviation.forced Feelite.PublicDeviation.overflow
check_composition MedianPair MedianPair \
    Feelite.MedianPair.lower_valid Feelite.MedianPair.select Feelite.MedianPair.central \
    Feelite.MedianPair.odd Feelite.MedianPair.even Feelite.MedianPair.even_bounded \
    Feelite.MedianPair.two Feelite.MedianPair.overflow
check_composition DecimalQuantize DecimalQuantize \
    Feelite.DecimalQuantize.bracket Feelite.DecimalQuantize.no_change Feelite.DecimalQuantize.nonpositive \
    Feelite.DecimalQuantize.storage_iff Feelite.DecimalQuantize.public_input Feelite.DecimalQuantize.coarse \
    Feelite.DecimalQuantize.round Feelite.DecimalQuantize.ceiling_overflow Feelite.DecimalQuantize.ceiling_one
check_composition DecimalDivision DecimalDivision \
    Feelite.DecimalDivision.division Feelite.DecimalDivision.modulo Feelite.DecimalDivision.grid \
    Feelite.DecimalDivision.public_remainder Feelite.DecimalDivision.public_modulo Feelite.DecimalDivision.quotient_bound \
    Feelite.DecimalDivision.rounded_fits Feelite.DecimalDivision.public_divround_zero Feelite.DecimalDivision.public_directed \
    Feelite.DecimalDivision.integer_overflow Feelite.DecimalDivision.fraction_overflow Feelite.DecimalDivision.remainder_overflow \
    Feelite.DecimalDivision.public_exact_overflow Feelite.DecimalDivision.public_rounded_overflow
check_composition DecimalMean DecimalMean \
    Feelite.DecimalSum.grouped Feelite.DecimalMean.rounded Feelite.DecimalMean.exact_grid \
    Feelite.DecimalMean.total_bound Feelite.DecimalMean.rounded_fits Feelite.DecimalMean.possible \
    Feelite.DecimalMean.calculate Feelite.DecimalMean.bounded Feelite.DecimalMean.half@mean.Kernel \
    Feelite.DecimalMean.odd_pair Feelite.DecimalMean.counterexamples
check_composition RoundedPowerLinked RoundedPowerLinked \
    Feelite.PowerStageLink.fields Feelite.PowerStageLink.stage_ok Feelite.LinkedPower.finish_holds \
    Feelite.LinkedPower.kernel Feelite.LinkedPower.drive_holds Feelite.LinkedPower.operation \
    Feelite.LinkedPower.operate_returned_number Feelite.LinkedPower.operate_returned_equal Feelite.LinkedPower.operate_observed_outcomes \
    Feelite.LinkedPower.operate_number_publication Feelite.LinkedPower.operate_precision_witness_if_numeric \
    Feelite.LinkedPower.operate_representation_agreement Feelite.LinkedPower.returned_number_publication_equiv Feelite.LinkedPower.operate_representation_publication
check_composition VarianceIntegrationAxioms VarianceIntegration \
    Feelite.VarianceWords.multiply Feelite.VarianceWords.add_magnitude Feelite.VarianceWords.subtract \
    Feelite.VarianceWords.add Feelite.VarianceFold.calculate Feelite.VarianceFinish.numerator \
    Feelite.VarianceCalculate.moments Feelite.VarianceCalculate.calculate Feelite.VarianceCaller.possible \
    Feelite.VarianceCaller.encoded Feelite.VarianceCaller.sample Feelite.VarianceCaller.overflow \
    Feelite.VariancePremises.satisfiable
check_composition_from DecimalRootCaller DecimalRootCaller 'DecimalRootCaller RootCallerDigits' \
    Feelite.DecimalRootCaller.build Feelite.DecimalRootCaller.overflow_ne Feelite.DecimalRootCaller.publish_result Feelite.DecimalRootCaller.stddev_of_sample \
    Feelite.DecimalRootCaller.stddev_of_contracts Feelite.DecimalRootCaller.sqrt_of_contracts \
    Feelite.DecimalRootCaller.stddev_call Feelite.DecimalRootCaller.sqrt_call \
    Feelite.DecimalRootCaller.stddev_overflow
check_composition RoundedPowerOperationOutcomes RoundedPowerOperation \
    Feelite.PowerOperation.lifted_number Feelite.PowerOperation.rounded_exact_integer Feelite.PowerOperation.operate_returned_number \
    Feelite.PowerOperation.operate_proved_returned_number Feelite.PowerOperation.lifted_failure Feelite.PowerOperation.operate_returned_equal \
    Feelite.PowerOperation.operate_allowed_failure Feelite.PowerOperation.operate_proved_returned_equal Feelite.PowerOperation.operate_proved_allowed_failure \
    Feelite.PowerOperation.operate_null_iff Feelite.PowerOperation.operate_observed_failure Feelite.PowerOperation.operate_observed_cutoff \
    Feelite.PowerOperation.operate_observed_outcomes
check_composition RoundedPowerComparison RoundedPowerComparison \
    Feelite.RoundedPowerComparison.extracted Feelite.RoundedPowerComparison.consistent
check_composition RoundedPowerPublication RoundedPowerDriverValue \
    Feelite.RoundedPowerDriver.rounded_unique Feelite.RoundedPowerDriver.rounded_existsUnique Feelite.RoundedPowerDriver.operation_overflow_iff_of_rounded \
    Feelite.RoundedPowerDriver.ends_returned_number Feelite.RoundedPowerDriver.ends_returned_failure Feelite.RoundedPowerDriver.ends_returned_number_agree \
    Feelite.RoundedPowerDriver.ends_number_failure_disjoint Feelite.RoundedPowerDriver.operation_boundary_exact Feelite.RoundedPowerDriver.operation_boundary_tie_up \
    Feelite.RoundedPowerDriver.operation_boundary_tie_down Feelite.RoundedPowerDriver.operation_overflow_threshold Feelite.RoundedPowerDriver.operation_overflow_threshold_tie \
    Feelite.RoundedPowerDriver.operate_number_below_threshold Feelite.RoundedPowerDriver.operate_failure_at_threshold Feelite.RoundedPowerDriver.operate_observed_threshold \
    Feelite.RoundedPowerDriver.operation_threshold_controls Feelite.RoundedPowerDriver.rounded_zero_threshold Feelite.RoundedPowerDriver.rounded_half_quantum_tie \
    Feelite.RoundedPowerDriver.rounded_nonzero_sign Feelite.RoundedPowerDriver.rounded_nonzero_minimum Feelite.RoundedPowerDriver.rounded_nonzero_range \
    Feelite.RoundedPowerDriver.rounded_zero_not_overflow Feelite.RoundedPowerDriver.operate_number_zero_and_range Feelite.RoundedPowerDriver.zero_threshold_controls \
    Feelite.RoundedPowerDriver.classified_allowed_value Feelite.RoundedPowerDriver.round_grid_fractional_bound Feelite.RoundedPowerDriver.rounded_publication_of_allowed \
    Feelite.RoundedPowerDriver.operate_number_publication Feelite.RoundedPowerDriver.power_publication_precision_witness Feelite.RoundedPowerDriver.operate_precision_witness_if_numeric
check_composition RootTick RootTick Feelite.RootTick.ratio Feelite.RootTick.sqrt Feelite.RootTick.deviation
check_composition StoredRoot StoredRoot Feelite.DecimalRootGrid.sqrt_grid Feelite.StoredRoot.inputs Feelite.StoredRoot.paths
check_composition SampleRatioIntegrationAxioms SampleRatioIntegration \
    Feelite.SampleRatioLeaves.sample_ratio Feelite.SampleRatioLeaves.decimal_sqrt Feelite.SampleRatioLeaves.boundary \
    Feelite.SampleRatio.statement Feelite.DecimalSqrt.boundary Feelite.MeanKernel.statement \
    Feelite.NormalizeFromLeaves.normalize_words_stored Feelite.ExactProduct.statement Feelite.DecimalSum.paths \
    Feelite.DecimalSum.bands Feelite.DecimalSum.same_result Feelite.DecimalSum.permuted \
    Feelite.DecimalSum.sum Feelite.DecimalAggregate.counterexamples Feelite.DecimalAggregate.product_outcome \
    Feelite.DecimalAggregate.mean_outcome Feelite.DecimalAggregate.product Feelite.DecimalAggregate.mean \
    Feelite.DecimalRoot.root Feelite.DecimalVariance.encode \
    Feelite.DecimalVariance.sample Feelite.DecimalVariance.overflow_pair
check_composition DecimalArithmetic DecimalArithmetic \
    Feelite.DecimalStorage.endpoints Feelite.DecimalStorage.outside Feelite.DecimalArithmetic.public_iff \
    Feelite.DecimalArithmetic.classification Feelite.DecimalArithmetic.public_arithmetic Feelite.DecimalArithmetic.correct Feelite.DecimalArithmetic.success_iff \
    Feelite.DecimalArithmetic.overflows
check_composition RoundedPowerKernelBridge RoundedPowerKernelBridge \
    Feelite.DecimalPower.stored Feelite.RoundedPowerKernelBridge.kernel Feelite.RoundedPowerKernelBridge.positive_new \
    Feelite.RoundedPowerKernelBridge.writer_agreement Feelite.RoundedPowerKernelBridge.operation
check_composition WordDivisionAgreement WordDivisionAgreement \
    Feelite.WordDivisionModel.word_at Feelite.WordDivisionModel.exact_words \
    Feelite.WordDivisionModel.quotient_unique Feelite.WordDivisionModel.model_result \
    Feelite.WordDivisionModel.same_output Feelite.WordDivisionModel.correspondence_iff \
    Feelite.WordDivisionModel.prefix_agrees Feelite.WordDivisionModel.complete_output
check_composition WordDivisionCallers WordDivisionCallers \
    Feelite.WordDivisionCallers.preparation Feelite.WordDivisionCallers.power_writer \
    Feelite.WordDivisionCallers.common_calls \
    Feelite.WordDivisionCallers.product
check_composition WordDivisionArithmetic WordDivisionArithmetic \
    Feelite.LinkedArithmetic.normalization_division
check_composition RepeatedSample RepeatedSample \
    Feelite.RepeatedSample.variance_eq Feelite.RepeatedSample.zero_filter_moments \
    Feelite.RepeatedSample.perfect_sample_square Feelite.RepeatedSample.finite_of_decimal_root \
    Feelite.RepeatedSample.prepared_count Feelite.RepeatedSample.sample \
    Feelite.RepeatedSample.sample_perfect_half_even
check_composition RootStorage RootStorage \
    Feelite.RootStorage.upper_tick Feelite.RootStorage.exception_iff Feelite.RootStorage.nonfinite \
    Feelite.RootStorage.witness Feelite.RootStorage.stored_indices Feelite.RootStorage.call
check_composition TranscendentalStorage TranscendentalStorage \
    Feelite.TranscendentalStorage.separate Feelite.TranscendentalStorage.exp_below \
    Feelite.TranscendentalStorage.exp_tick Feelite.TranscendentalStorage.log_magnitude \
    Feelite.TranscendentalStorage.log_tick Feelite.TranscendentalStorage.exp_result \
    Feelite.TranscendentalStorage.log_result
check_composition TranscendentalCaller TranscendentalCaller \
    Feelite.TranscendentalCaller.positive_iff \
    Feelite.TranscendentalCaller.log_guard Feelite.TranscendentalCaller.sqrt_guard
check_composition TranscendentalEquality TranscendentalEquality \
    Feelite.TranscendentalEquality.reduced Feelite.TranscendentalEquality.same_nonzero \
    Feelite.TranscendentalEquality.zero_kernel Feelite.TranscendentalEquality.sqrt_accepts \
    Feelite.TranscendentalEquality.same_root
check_composition Identifier Identifier \
    Feelite.Identifier.exclusions Feelite.Identifier.name_character Feelite.Identifier.normalization \
    Feelite.Identifier.step Feelite.Identifier.scan \
    Feelite.Identifier.accepts Feelite.Identifier.alphabet
check_composition ExpLogShared ExpLogShared \
    Feelite.ExpLogShared.align \
    Feelite.ExpLogShared.mulCarry Feelite.ExpLogShared.premises
check_composition WordDivisionProjection WordDivisionProjection \
    Feelite.WordDivisionProjection.from_euclidean Feelite.WordDivisionProjection.model_agrees \
    Feelite.WordDivisionProjection.projections@parity.Kernel@indices.Kernel
check_composition WordDivisionDiscard WordDivisionDiscard \
    Feelite.WordDivisionDiscard.contracts_from_euclidean Feelite.WordDivisionDiscard.model_agrees \
    Feelite.WordDivisionDiscard.discard
check_composition WriterCapture WriterCapture \
    Feelite.WriterCapture.restore \
    Feelite.WriterCapture.split \
    Feelite.WriterCapture.agrees \
    Feelite.WriterCapture.bytes@text.Kernel \
    Feelite.WriterCapture.storage \
    Feelite.WriterCapture.power@power.Kernel
check_composition DecimalPowerTable DecimalPowerTable \
    Feelite.DecimalPowerTable.powers10_correct
check_composition LimbDigitCount LimbDigitCount \
    Feelite.LimbDigitCount.computed \
    Feelite.LimbDigitCount.decimal_digits Feelite.LimbDigitCount.writer_iff
check_composition PowerBudgetInputs PowerBudgetInputs \
    Feelite.PowerBudgetInputs.initialized \
    Feelite.PowerBudgetInputs.consumed Feelite.PowerBudgetInputs.spent \
    Feelite.PowerBudgetInputs.checked_charges Feelite.PowerBudgetInputs.after_checked_debits \
    Feelite.PowerBudgetInputs.power_remaining_bound
check_composition PowerScaleInputs PowerScaleInputs \
    Feelite.PowerScaleInputs.default_value Feelite.PowerScaleInputs.make_scale \
    Feelite.PowerScaleInputs.reject_scale Feelite.PowerScaleInputs.scale_value \
    Feelite.PowerScaleInputs.configured Feelite.PowerScaleInputs.selected_bound \
    Feelite.PowerScaleInputs.initialized
check_composition PowerBudgetOperation PowerBudgetOperation \
    Feelite.PowerBudgetInputs.returned_number_with_configured_scale
check_composition PowerAccountSpend PowerAccountSpend \
    Feelite.PowerAccountSpend.zero Feelite.PowerAccountSpend.positive_forwards Feelite.PowerAccountSpend.failures \
    Feelite.PowerAccountSpend.debit Feelite.PowerAccountSpend.matches_spend
check_composition PowerAccountCaller PowerAccountCaller \
    Feelite.PowerAccountCaller.before_stage_matches_spend Feelite.PowerAccountCaller.pass_with_account
check_composition TranscendentalInputs TranscendentalInputs \
    Feelite.TranscendentalInputs.scans \
    Feelite.TranscendentalInputs.roots
check_composition PowerAccountResults PowerAccountResults \
    Feelite.PowerAccountResults.charged Feelite.PowerAccountResults.inputs Feelite.PowerAccountResults.pass \
    Feelite.PowerAccountResults.outcomes
check_composition InputValue PreparedInput \
    Feelite.PrepareInput.binding_size Feelite.PrepareInput.actual_cmp \
    Feelite.PrepareInput.actual_err_map Feelite.PrepareInput.byte_equality \
    Feelite.PrepareInput.actual_search Feelite.PrepareInput.listed_has_exact_slot \
    Feelite.PrepareInput.unlisted_misses Feelite.PrepareInput.unlisted_slot Feelite.PrepareInput.unique_slot \
    Feelite.PrepareInput.slot_provenance Feelite.PrepareInput.declaration_bound \
    Feelite.PrepareInput.unlisted_halts Feelite.PrepareInput.at_slot \
    Feelite.PrepareInput.duplicate_halts Feelite.PrepareInput.shape_at \
    Feelite.PrepareInput.shape_failure Feelite.PrepareInput.insert_step Feelite.PrepareInput.unfold_loop \
    Feelite.PrepareInput.initial Feelite.PrepareInput.serve Feelite.PrepareInput.environment_clone \
    Feelite.PrepareInput.complete Feelite.PrepareInput.prefix_result Feelite.PrepareInput.reject_name \
    Feelite.PrepareInput.reject_duplicate Feelite.PrepareInput.function_flag \
    Feelite.PrepareInput.accepted_iff Feelite.PrepareInput.exceeds \
    Feelite.PrepareInput.rejected Feelite.PrepareInput.accept_row \
    Feelite.PrepareInput.refuse_row Feelite.PrepareInput.stored_values \
    Feelite.PrepareInput.accepted_without_traversal
check_composition SlotHasherReturns SlotHasherReturns \
    Feelite.SlotHasherReturns.default Feelite.SlotHasherReturns.add Feelite.SlotHasherReturns.finish \
    Feelite.SlotHasherReturns.write Feelite.SlotHasherReturns.write_usize
check_composition IterationCursor IterationCursor \
    Feelite.IterationNumber.exact_integer Feelite.IterationCursor.open_range \
    Feelite.IterationCursor.descending Feelite.IterationCursor.stop \
    Feelite.IterationCursor.advance Feelite.IterationCursor.remaining_rows \
    Feelite.IterationCursor.inclusive Feelite.IterationCursor.converted \
    Feelite.IterationCursor.unsupported Feelite.IterationCursor.all_rows \
    Feelite.IterationCursor.opens_iff Feelite.IterationCursor.open_null \
    Feelite.IterationCursor.open_null_left Feelite.IterationCursor.open_null_right
check_composition IterationRejection IterationRejection \
    Feelite.IterationRejection.satisfiable Feelite.IterationRejection.subset \
    Feelite.IterationRejection.endpoint Feelite.IterationRejection.rejected_iff
check_composition PowerCompletion PowerCompletion \
    Feelite.PowerDiagnostics.satisfiable Feelite.PowerDiagnostics.domain_error \
    Feelite.PowerDiagnostics.range_error Feelite.PowerCompletion.terminates \
    Feelite.PowerCompletion.complete Feelite.PowerCompletion.mismatch_error \
    Feelite.PowerCompletion.arithmetic_error Feelite.PowerCompletion.operands
check_composition OutcomeDelivery OutcomeDelivery \
    Feelite.OutcomeDelivery.value_result Feelite.OutcomeDelivery.at_source \
    Feelite.OutcomeDelivery.semantic Feelite.OutcomeDelivery.operator_text \
    Feelite.OutcomeDelivery.failed Feelite.OutcomeDelivery.diagnostic Feelite.OutcomeDelivery.stopped \
    Feelite.OutcomeDelivery.refused Feelite.OutcomeDelivery.accepted
check_composition PowerLoop PowerLoop \
    Feelite.PowerBinary.dispatch@power.Dispatch Feelite.PowerBinary.converted Feelite.PowerBinary.stopped Feelite.PowerBinary.forwarded \
    Feelite.PowerBinary.conversions Feelite.PowerBinary.limit Feelite.PowerBinary.charge \
    Feelite.PowerBinary.pass Feelite.PowerBinary.drive@power.Boundary Feelite.PowerBinary.requests \
    Feelite.PowerBinary.simulation@power.Dispatch Feelite.PowerBinary.correct
check_composition OrderingResult OrderingResult \
    Feelite.NumericDispatch.dispatch@order.Dispatch Feelite.NumericDispatch.nulls@order.Dispatch \
    Feelite.NumericDispatch.mismatch@order.Dispatch Feelite.NumericDispatch.compared@order.Dispatch \
    Feelite.NumericDispatch.numbers@order.Dispatch Feelite.NumericDispatch.diagnostic@order.Dispatch \
    Feelite.NumericDispatch.exact@order.Dispatch
check_composition EqualityDispatch EqualityDispatch \
    Feelite.EqualityDispatch.rejected@equality.Dispatch \
    Feelite.EqualityDispatch.dispatch@equality.Dispatch \
    Feelite.EqualityDispatch.returned@equality.Dispatch \
    Feelite.EqualityDispatch.failed@equality.Dispatch
check_composition BinaryNumbers BinaryNumbers \
    Feelite.BinaryArithmetic.selection Feelite.BinaryArithmetic.valid Feelite.BinaryArithmetic.numbers@arithmetic.Dispatch@division.Dispatch \
    Feelite.BinaryArithmetic.dispatch@arithmetic.Dispatch@division.Dispatch Feelite.BinaryArithmetic.issue \
    Feelite.BinaryArithmetic.exact_operations@arithmetic.Dispatch Feelite.BinaryArithmetic.division_by_zero@division.Dispatch \
    Feelite.BinaryArithmetic.nonterminating Feelite.BinaryArithmetic.quotient@division.Dispatch \
    Feelite.BinaryArithmetic.nonterminatingFromWords@division.Dispatch
check_composition ScalarDivision ScalarDivision \
    Feelite.ScalarDivision.rejected@division.Dispatch \
    Feelite.ScalarDivision.dispatch@division.Dispatch \
    Feelite.ScalarDivision.null_argument@division.Dispatch \
    Feelite.ScalarDivision.division \
    Feelite.ScalarDivision.divisionFromWords@division.Dispatch
check_composition ScalarModulo ScalarModulo \
    Feelite.ScalarModulo.rejected@modulo.Dispatch \
    Feelite.ScalarModulo.dispatch@modulo.Dispatch \
    Feelite.ScalarModulo.null_argument@modulo.Dispatch \
    Feelite.ScalarModulo.remainder \
    Feelite.ScalarModulo.remainderFromWords@modulo.Dispatch
check_composition ScalarRound ScalarRound \
    Feelite.ScalarRound.rejected@rounding.Dispatch \
    Feelite.ScalarRound.dispatch@rounding.Dispatch \
    Feelite.ScalarRound.refused@rounding.Dispatch \
    Feelite.ScalarRound.null_argument@rounding.Dispatch \
    Feelite.ScalarRound.rounded \
    Feelite.ScalarRound.roundedFromWords@rounding.Dispatch
check_composition ScalarSingle ScalarSingle \
    Feelite.ScalarSingle.rejected@parity.Dispatch@sign.Dispatch \
    Feelite.ScalarSingle.dispatch@parity.Dispatch@sign.Dispatch \
    Feelite.ScalarSingle.null_argument@parity.Dispatch@sign.Dispatch \
    Feelite.ScalarSingle.parity_result \
    Feelite.ScalarSingle.parityFromWords@parity.Dispatch \
    Feelite.ScalarSingle.absolute \
    Feelite.ScalarSingle.absoluteFromWords@sign.Dispatch
check_composition BinaryText BinaryText \
    Feelite.BinaryText.total Feelite.BinaryText.data_units Feelite.BinaryText.units Feelite.BinaryText.converted \
    Feelite.BinaryText.dispatch@arithmetic.Dispatch Feelite.BinaryText.joined Feelite.BinaryText.byte_count \
    Feelite.BinaryText.oversized Feelite.BinaryText.accounted Feelite.BinaryText.correct@arithmetic.Dispatch
check_composition RoundedPowerComposition RoundedPowerComposition \
    Feelite.RoundedPowerComposition.stage
check_composition PowerAssign PowerAssign \
    Feelite.PowerAssign.loop_eq Feelite.PowerAssign.read \
    Feelite.PowerAssign.write Feelite.PowerAssign.project \
    Feelite.PowerAssign.run Feelite.PowerAssign.control \
    Feelite.PowerAssign.restore Feelite.PowerAssign.full
check_composition PowerSubtract PowerSubtract \
    Feelite.PowerSubtract.last Feelite.PowerSubtract.digits \
    Feelite.PowerSubtract.agree Feelite.PowerSubtract.difference \
    Feelite.PowerSubtract.rejected Feelite.PowerSubtract.after_compare
check_composition SeparateTraversal SeparateTraversal \
    Feelite.SeparateTraversal.read Feelite.SeparateTraversal.step \
    Feelite.SeparateTraversal.stop Feelite.SeparateTraversal.walk \
    Feelite.SeparateTraversal.result Feelite.SeparateTraversal.euclidean
check_composition DivisionZipAgreement DivisionZipAgreement \
    Feelite.DivisionZipAgreement.init Feelite.DivisionZipAgreement.step \
    Feelite.DivisionZipAgreement.stop Feelite.DivisionZipAgreement.paired \
    Feelite.DivisionZipAgreement.traversal
check_composition DivisionWords DivisionWords \
    Feelite.DivisionWords.word \
    Feelite.DivisionWords.inPlace \
    Feelite.DivisionWords.separate \
    Feelite.DivisionWords.divide@division.Kernel Feelite.DivisionWords.divideFixed@division.Kernel
check_composition DivisionResults DivisionResults \
    Feelite.DivisionResults.interval Feelite.DivisionResults.drop \
    Feelite.DivisionResults.padding Feelite.DivisionResults.expLog Feelite.DivisionResults.leaves \
    Feelite.DivisionResults.normalize Feelite.DivisionResults.fixed
check_composition DecimalTrailingZeros DecimalTrailingZeros Feelite.DecimalTrailingZeros.of_padding
check_composition DecimalClassificationProved DecimalClassificationProved \
    Feelite.DecimalClassificationProved.digitCount Feelite.DecimalClassificationProved.contracts \
    Feelite.DecimalClassificationProved.Calls.contracts \
    Feelite.DecimalClassificationProved.classifyNumber@range.Kernel \
    Feelite.DecimalClassificationProved.fromExact@range.Kernel \
    Feelite.DecimalClassificationProved.storage@range.Kernel
check_composition DigitStorage DigitStorage Feelite.BoundaryCommon.store_of_digits
check_composition BoundaryDigits BoundaryDigits \
    Feelite.BoundaryDigits.arithmetic@arithmetic.Boundary Feelite.BoundaryDigits.division@division.Boundary Feelite.BoundaryDigits.modulo@modulo.Boundary \
    Feelite.BoundaryDigits.rounding@rounding.Boundary Feelite.BoundaryDigits.operator@arithmetic.Boundary@division.Boundary \
    Feelite.BoundaryDigits.correct@arithmetic.Boundary Feelite.BoundaryDigits.success_iff@arithmetic.Boundary Feelite.BoundaryDigits.public_arithmetic@arithmetic.Boundary
check_composition ArithmeticProduct ArithmeticProduct \
    feelite_decnum.WithExchange.Product.kernel@arithmetic.Kernel
check_composition ModuloWords ModuloWords \
    Feelite.ModuloWords.separate Feelite.ModuloWords.inPlace \
    Feelite.ModuloWords.modulo@modulo.Kernel \
    Feelite.ModuloWords.decimalModulo@modulo.Kernel Feelite.ModuloWords.decimalModuloCohort@modulo.Kernel
check_composition ModuloProduct ModuloProduct \
    feelite_decnum.BorrowedProduct.moduloKernel
check_composition WideProduct WideProduct \
    feelite_decnum.BorrowedProduct.wideProduct@explog.Kernel \
    feelite_decnum.BorrowedProduct.coefficient@product.Kernel \
    RootCall.BorrowedProduct.variance@stddev.Boundary
check_composition ArithmeticMultiply ArithmeticMultiply \
    feelite_decnum.BorrowedProduct.available feelite_decnum.BorrowedProduct.agrees
check_composition DivisionMultiply DivisionMultiply \
    feelite_decnum.BorrowedProduct.available feelite_decnum.BorrowedProduct.agrees
check_composition ModuloMultiply ModuloMultiply \
    feelite_decnum.BorrowedProduct.available feelite_decnum.BorrowedProduct.agrees
check_composition NumberDomainMultiply NumberDomainMultiply \
    feelite.BorrowedProduct.available feelite.BorrowedProduct.agrees
check_composition ArithmeticMultiplyValue ArithmeticMultiplyValue feelite_decnum.BorrowedProduct.product
check_composition DivisionMultiplyValue DivisionMultiplyValue feelite_decnum.BorrowedProduct.product
check_composition ModuloMultiplyValue ModuloMultiplyValue feelite_decnum.BorrowedProduct.product
check_composition NumberDomainMultiplyValue NumberDomainMultiplyValue feelite.BorrowedProduct.product
check_composition ArithmeticCombine ArithmeticCombine \
    feelite_decnum.BorrowedCombine.available feelite_decnum.BorrowedCombine.agrees
check_composition DivisionCombine DivisionCombine \
    feelite_decnum.BorrowedCombine.available feelite_decnum.BorrowedCombine.agrees
check_composition ModuloCombine ModuloCombine \
    feelite_decnum.BorrowedCombine.available feelite_decnum.BorrowedCombine.agrees
check_composition NumberDomainCombine NumberDomainCombine \
    feelite.BorrowedCombine.available feelite.BorrowedCombine.agrees
check_composition NormalizeExchange NormalizeExchange Feelite.NormalizeExchange.available
check_composition ArithmeticExchange ArithmeticExchange \
    feelite_decnum.WithExchange.body feelite_decnum.WithExchange.trailingZeros \
    feelite_decnum.WithExchange.normalization feelite_decnum.WithExchange.kernel
check_composition DivisionExchange DivisionExchange \
    feelite_decnum.WithExchange.body feelite_decnum.WithExchange.trailingZeros \
    feelite_decnum.WithExchange.normalization feelite_decnum.WithExchange.kernel
check_composition ModuloExchange ModuloExchange \
    feelite_decnum.WithExchange.body feelite_decnum.WithExchange.trailingZeros feelite_decnum.WithExchange.kernel
check_composition NumberDomainExchange NumberDomainExchange \
    feelite.WithExchange.body feelite.WithExchange.trailingZeros feelite.WithExchange.normalization
check_composition ArithmeticDivision ArithmeticDivision \
    Feelite.ArithmeticDivision.separate Feelite.ArithmeticDivision.inPlace \
    Feelite.ArithmeticDivision.same_prefix Feelite.ArithmeticDivision.primitives \
    Feelite.ArithmeticDivision.canonical Feelite.ArithmeticDivision.success_iff \
    Feelite.ArithmeticDivision.kernel_result@arithmetic.Kernel \
    Feelite.ArithmeticDivision.normalization@arithmetic.Kernel \
    Feelite.ArithmeticDivision.kernel_with_exchange@arithmetic.Kernel
check_composition PowerPreparation PowerPreparation \
    Feelite.PowerPreparation.prepare@power.Boundary \
    Feelite.PowerPreparation.finish@power.Boundary
check_composition IntegerBoundary IntegerBoundary \
    Feelite.IntegerBoundary.contracts \
    Feelite.IntegerBoundary.projections@parity.Boundary@indices.Boundary
check_composition SignPadding SignPadding \
    Feelite.SignPadding.signs@sign.Kernel
check_composition AggregateDivision AggregateDivision \
    Feelite.AggregateDivision.separate \
    Feelite.AggregateDivision.separate_positive \
    Feelite.AggregateDivision.contracts \
    Feelite.AggregateDivision.calculate@mean.Kernel
check_composition RootArithmetic RootArithmetic \
    Feelite.RootArithmetic.roots@sqrt.Kernel@stddev.Kernel \
    Feelite.RootArithmetic.sqrt@sqrt.Boundary
check_composition RootKernelCalls RootKernelCalls \
    Feelite.RootKernelCalls.preparation@sqrt.Kernel@stddev.Kernel Feelite.RootKernelCalls.ready@stddev.Kernel \
    Feelite.RootKernelCalls.boundary@sqrt.Kernel Feelite.RootKernelCalls.paths@sqrt.Kernel \
    Feelite.RootKernelCalls.sqrtTick@sqrt.Kernel Feelite.RootKernelCalls.deviation@stddev.Kernel \
    Feelite.RootKernelCalls.stddevCall@stddev.Kernel
check_composition ExpLogKernelCalls ExpLogKernelCalls \
    Feelite.ExpLogKernelCalls.expSame@explog.Kernel Feelite.ExpLogKernelCalls.logSame@explog.Kernel \
    Feelite.ExpLogKernelCalls.expContract@explog.Kernel Feelite.ExpLogKernelCalls.logContract@explog.Kernel
check_composition CoreDivision CoreDivision \
    Feelite.CoreDivision.quotient Feelite.CoreDivision.quantize \
    Feelite.CoreDivision.integer Feelite.CoreDivision.PaddingCalls.contracts \
    Feelite.CoreDivision.withoutPadding
check_composition DecimalConversion DecimalConversion \
    Feelite.DecimalConversion.fixed@literals.Kernel \
    Feelite.DecimalConversion.text@text.Kernel
check_composition CoreWriter CoreWriter \
    Feelite.CoreWriter.same Feelite.CoreWriter.standard \
    Feelite.CoreWriter.provider Feelite.CoreWriter.writer
check_composition BlockWriter BlockWriter \
    Feelite.BlockWriter.digit Feelite.BlockWriter.walk \
    Feelite.BlockWriter.block Feelite.BlockWriter.step \
    Feelite.BlockWriter.split Feelite.BlockWriter.provider
check_composition QuantizeWords QuantizeWords \
    Feelite.QuantizeWords.word \
    Feelite.QuantizeWords.contracts \
    Feelite.QuantizeWords.quantize@rounding.Kernel
check_composition WordDivisionTraversal WordDivisionTraversal \
    Feelite.WordDivisionTraversal.flip_twice Feelite.WordDivisionTraversal.write \
    Feelite.WordDivisionTraversal.step Feelite.WordDivisionTraversal.stop \
    Feelite.WordDivisionTraversal.walk Feelite.WordDivisionTraversal.result \
    Feelite.WordDivisionTraversal.agrees Feelite.WordDivisionTraversal.divide
check_composition ExactBoundary ExactBoundary \
    Feelite.ExactBoundary.storage Feelite.ExactBoundary.limits \
    Feelite.ExactBoundary.adjacent Feelite.ExactBoundary.kernel_iff \
    Feelite.ExactBoundary.pair Feelite.ExactBoundary.product \
    Feelite.ExactBoundary.wide
check_composition PowerAgreement PowerAgreement \
    Feelite.PowerAgreement.premises Feelite.PowerAgreement.stage@power.Kernel \
    Feelite.PowerAgreement.binary \
    Feelite.PowerAgreement.binaryFromWords@power.Dispatch
check_composition RootMidpoint RootMidpoint \
    Feelite.RootMidpoint.places Feelite.RootMidpoint.minimum \
    Feelite.RootMidpoint.possible Feelite.RootMidpoint.strict \
    Feelite.RootMidpoint.sqrt Feelite.RootMidpoint.zero \
    Feelite.RootMidpoint.four Feelite.RootMidpoint.translated
check_composition PowerReciprocal PowerReciprocal \
    Feelite.PowerReciprocal.inner Feelite.PowerReciprocal.divide \
    Feelite.PowerReciprocal.double Feelite.PowerReciprocal.endpoint \
    Feelite.PowerReciprocal.control
check_composition PowerDigitWrite PowerDigitWrite \
    Feelite.PowerDigitWrite.init Feelite.PowerDigitWrite.forward \
    Feelite.PowerDigitWrite.write Feelite.PowerDigitWrite.construct Feelite.PowerDigitWrite.fromWords
check_composition PowerQuantization PowerQuantization \
    Feelite.PowerQuantization.quantize Feelite.PowerQuantization.image \
    Feelite.PowerQuantization.convert Feelite.PowerQuantization.raw Feelite.PowerQuantization.control
check_composition PowerOperationWriterBridge PowerOperationWriterBridge \
    Feelite.PowerOperation.drive_holds_with_writer_provider Feelite.PowerOperation.operation_holds_with_writer_provider

check_bundles
(
    parent="$out"
    out="$parent/ExactProof"
    python3 -B "$here/prepare-exact-operators.py" "$parent" "$out" >"$parent/exact-modules.txt" ||
        fail 'Cannot isolate the exact arithmetic extraction'
    export LEAN_PATH="$out:$paths"
    compile_exact() {
        local module
        while IFS= read -r module; do printf '%s\t%s\n' "$out" "$module"; done <"$1" >"$out/modules.list" ||
            fail 'Cannot register the modules'
        compile_modules "$out/modules.list"
    }
    compile_exact "$parent/exact-modules.txt"
    axioms NormalizeLinkEquality NormalizeLinkEquality
    axioms ExactProofTryFromPayload ExactArithmeticTryFromPayload NormalizeDivisionReference/DivisionTryFromPayload
    axioms ExactProofRepairTies ArithmeticCombine ArithmeticMultiply ArithmeticExchange \
        NormalizeDivisionReference/DivisionCombine NormalizeDivisionReference/DivisionMultiply \
        NormalizeDivisionReference/DivisionExchange
    axioms ArithmeticClassification ArithmeticClassification
    check_composition ArithmeticClassification ArithmeticClassification \
        Feelite.BoundaryCommon.built_of_classifier Feelite.BoundaryCommon.store_exact \
        Feelite.BoundaryArithmeticProof.with_kernel_storage Feelite.ArithmeticPrecision.overflows_for \
        Feelite.ArithmeticPrecision.calls_iff_for Feelite.ExactOperators.Calls.contracts \
        Feelite.ArithmeticClassification.classify \
        Feelite.ArithmeticClassification.arithmetic Feelite.ArithmeticClassification.calls_iff \
        Feelite.ArithmeticClassification.value_call
    axioms ExactOperators ArithmeticWordOrder ExactPublication ExactOperators
    axioms ModuloStorage ModuloStorage
    axioms DivisionStorage DivisionStorage
    axioms RoundingStorage RoundingStorage
    check_composition RoundingStorage RoundingStorage \
        Feelite.RoundingStorage.combine \
        Feelite.RoundingStorage.round@rounding.Boundary
    check_composition DivisionStorage DivisionStorage \
        Feelite.DivisionStorage.normalize \
        Feelite.DivisionStorage.Core.comparison \
        Feelite.DivisionStorage.Core.contracts \
        Feelite.DivisionStorage.divide@division.Boundary
    check_composition ModuloStorage ModuloStorage \
        Feelite.ModuloStorage.multiply \
        Feelite.ModuloStorage.contracts \
        Feelite.ModuloStorage.modulo@modulo.Boundary
    check_composition ExactOperators ExactOperators \
        Feelite.ArithmeticWordOrder.premise \
        Feelite.ExactOperators.publish@arithmetic.Dispatch Feelite.ExactOperators.normalize Feelite.ExactOperators.core \
        Feelite.BoundaryCommon.store_exact Feelite.ExactOperators.domain Feelite.ExactOperators.boundary@arithmetic.Boundary \
        Feelite.ExactOperators.stored@arithmetic.Dispatch Feelite.ExactOperators.public_operands@arithmetic.Dispatch \
        Feelite.ExactOperators.binary@arithmetic.Dispatch

    check_bundles
    out="$parent/LinearProof"
    mkdir "$out" || fail 'Cannot create the linear proof directory'
    python3 -B "$here/link-linear-model.py" --outcome "$here/extracted/OutcomeCalls.lean" "$out/OutcomeCalls.lean" ||
        fail 'Cannot link the shared AST to the value model'
    cp "$here/extracted/LinearModel.lean" "$out/" || fail 'Cannot prepare the linear evaluator'
    printf '%s\n' OutcomeCalls LinearModel >"$parent/linear-modules.txt"
    export LEAN_PATH="$out:$parent/ExactProof:$parent:$paths"
    compile_exact "$parent/linear-modules.txt"
    (
        out="$parent/IntervalIndexInstructions"
        mkdir "$out" || fail 'Cannot create the interval and index proof directory'
        for module in LinearExact LinearOrdering LinearInterval IntervalInstructions IntervalLowering IntervalRun IntervalCursor IntervalList IntervalMachine IntervalLiteralRun; do
            cp "$(python3 -B "$here/proof_sources.py" path "$here" "$module.lean")" "$out/" || fail "Cannot prepare $module"
            printf '%s\n' "$module"
        done >"$out/selected-modules.txt"
        export LEAN_PATH="$out:$parent/LinearProof:$parent/ExactProof:$parent:$paths"
        compile_exact "$out/selected-modules.txt"
        for module in NumberCloneSpec NumberCloneProof NumberCopyConnections; do
            printf '%s\t%s\n' "$here" "$module"
        done >"$out/number-copy-modules.tsv"
        compile_modules "$out/number-copy-modules.tsv"
        axioms NumberCloneProof NumberCloneProof
    )
    out="$parent/LinearProgramProof"
    mkdir "$out" || fail 'Cannot create the public linear proof directory'
    python3 -B "$here/link-linear-program.py" --stage "$parent" "$out" ||
        fail 'Cannot prepare linked public evaluation and compilation'
    printf '%s\n' NormalizeReference/NumberDomainProbe NumberDomainProbe OperandCalls OutcomeCalls \
        ProgramInputs OperationBudgetProbe DirectCalls NumberPublication LinearModel ProgramEvaluation \
        PrepareInputProbe LiteralCalls AtomCalls InputLookup FindProbe PlainCalls WidthCalls IdentifierCall \
        LexerCalls ReferenceCalls ParserCalls LinearCompileCalls >"$parent/linear-program-modules.txt"
    export LEAN_PATH="$out:$parent/ExactProof:$parent:$paths"
    compile_exact "$parent/linear-program-modules.txt"
    for module in WideSlotsFinalStatementTypes EvaluationSlotsFinalStatementTypes NumberSlotInitializationProof; do
        printf '%s\t%s\n' "$here" "$module"
    done >"$out/number-slot-modules.tsv"
    compile_modules "$out/number-slot-modules.tsv"
    axioms NumberSlotInitializationProof NumberSlotInitializationProof
    out="$parent/CallProof"
    python3 -B "$here/prepare-call-proofs.py" "$parent" "$out" >"$parent/call-modules.tsv" ||
        fail 'Cannot prepare the linear call proofs'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/call-modules.tsv"
    out="$parent/AggregateProof"
    python3 -B "$here/prepare-aggregate-proofs.py" "$parent" "$out" >"$parent/aggregate-modules.tsv" ||
        fail 'Cannot prepare the linear aggregate proofs'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/aggregate-modules.tsv"
    for module in CProgramPremiseWitness IteratorPremiseWitness; do
        printf '%s\t%s\n' "$here" "$module"
    done >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms CProgramPremiseWitness CProgramPremiseWitness
    check_composition CProgramPremiseWitness CProgramPremiseWitness \
        Feelite.CProgramPremiseWitness.programTake_iff \
        Feelite.CProgramPremiseWitness.slotsTake_iff \
        Feelite.CProgramPremiseWitness.satisfiable
    axioms IteratorPremiseWitness IteratorPremiseWitness
    check_composition IteratorPremiseWitness IteratorPremiseWitness \
        Feelite.IteratorPremiseWitness.cloneYields_iff \
        Feelite.IteratorPremiseWitness.mapYields_iff \
        Feelite.IteratorPremiseWitness.maps_iff \
        Feelite.IteratorPremiseWitness.arrayMaps_iff \
        Feelite.IteratorPremiseWitness.filterCopies_iff \
        Feelite.IteratorPremiseWitness.mapCopies_iff \
        Feelite.IteratorPremiseWitness.arrayMapCopies_iff \
        Feelite.IteratorPremiseWitness.arrayCopies_iff \
        Feelite.IteratorPremiseWitness.arrayRead_iff \
        Feelite.IteratorPremiseWitness.copies_iff \
        Feelite.IteratorPremiseWitness.varianceMaps_iff \
        Feelite.IteratorPremiseWitness.filterOf_iff \
        Feelite.IteratorPremiseWitness.satisfiable \
        Feelite.IteratorPremiseWitness.aggregateSatisfiable
    axioms SingleMean SingleMean
    check_composition SingleMean SingleMean \
        Feelite.SingleMean.fits@mean.Dispatch \
        Feelite.SingleMean.mean \
        Feelite.SingleMean.observed \
        Feelite.SingleMean.context \
        Feelite.SingleMean.basic \
        Feelite.SingleMean.meanFromWords@mean.Dispatch \
        Feelite.SingleMean.observedFromWords@mean.Dispatch \
        Feelite.SingleMean.contextFromWords@mean.Dispatch \
        Feelite.SingleMean.basicFromWords@mean.Dispatch

    axioms MeanResult MeanResult
    check_composition MeanResult MeanResult \
        Feelite.MeanPair.answer \
        Feelite.MeanPair.stored \
        Feelite.MeanResult.observed \
        Feelite.MeanResult.context \
        Feelite.MeanResult.basic \
        Feelite.MeanResult.mean \
        Feelite.MeanResult.median \
        Feelite.MeanPair.answerFromWords@mean.Dispatch \
        Feelite.MeanPair.storedFromWords@mean.Dispatch \
        Feelite.MeanResult.observedFromWords@mean.Dispatch \
        Feelite.MeanResult.contextFromWords@mean.Dispatch \
        Feelite.MeanResult.basicFromWords@mean.Dispatch \
        Feelite.MeanResult.meanFromWords@mean.Dispatch \
        Feelite.MeanResult.medianFromWords@mean.Dispatch
    axioms AggregateOutcomes AggregatePublication AggregateOutcomes
    check_composition AggregateOutcomes AggregateOutcomes \
        Feelite.AggregatePublication.success_iff Feelite.AggregatePublication.mean_success_iff Feelite.AggregatePublication.stored \
        Feelite.AggregatePublication.sum_mean Feelite.AggregatePublication.even Feelite.AggregatePublication.product \
        Feelite.AggregatePublication.prepare Feelite.AggregateOutcomes.at_most_two \
        Feelite.AggregateOutcomes.three_or_more Feelite.AggregateOutcomes.restored \
        Feelite.AggregateOutcomes.mean_median
    axioms ExpandedOutput ExpandedOutput
    check_composition ExpandedOutput ExpandedOutput Feelite.ExpandedOutput.terms
    axioms MeanBoundary MeanBoundary
    check_composition MeanBoundary MeanBoundary \
        Feelite.MeanBoundary.nearest Feelite.MeanBoundary.classify \
        Feelite.MeanBoundary.pair Feelite.MeanBoundary.inputs
    axioms MeanDelivery MeanDelivery
    check_composition MeanDelivery MeanDelivery \
        Feelite.MeanBoundary.data \
        Feelite.MeanBoundary.average \
        Feelite.MedianReader.collect@mean.Boundary \
        Feelite.MedianReader.selection@mean.Boundary \
        Feelite.MedianReader.prepared \
        Feelite.MedianReader.preparedFromWords@mean.Boundary \
        Feelite.MeanBoundary.even \
        Feelite.MeanBoundary.meanDelivered \
        Feelite.MeanBoundary.medianDelivered \
        Feelite.MeanBoundary.fromWords@mean.Boundary@mean.Kernel \
        Feelite.MedianReader.stable@extrema.Boundary \
        Feelite.MedianReader.ordered@extrema.Boundary \
        Feelite.MedianReader.ranked@extrema.Boundary \
        Feelite.MeanBoundary.oddDelivered@extrema.Boundary
    axioms ProductReader ProductLoops ProductReader
    check_composition ProductReader ProductReader \
        Feelite.ProductLoops.stored \
        Feelite.ProductLoops.storedFromWords@product.Kernel \
        Feelite.ProductReader.kernel \
        Feelite.ProductReader.kernelFromWords@product.Kernel
    axioms SingleProduct SingleProduct
    check_composition SingleProduct SingleProduct \
        Feelite.SingleProduct.product \
        Feelite.SingleProduct.observed \
        Feelite.SingleProduct.context \
        Feelite.SingleProduct.basic \
        Feelite.SingleProduct.productFromWords@product.Dispatch \
        Feelite.SingleProduct.observedFromWords@product.Dispatch \
        Feelite.SingleProduct.contextFromWords@product.Dispatch \
        Feelite.SingleProduct.basicFromWords@product.Dispatch

    axioms ProductResult ProductResult
    check_composition ProductResult ProductResult \
        Feelite.ProductResult.pair \
        Feelite.ProductResult.observed \
        Feelite.ProductResult.context \
        Feelite.ProductResult.basic \
        Feelite.ProductResult.pairFromWords@product.Dispatch \
        Feelite.ProductResult.observedFromWords@product.Dispatch \
        Feelite.ProductResult.contextFromWords@product.Dispatch \
        Feelite.ProductResult.basicFromWords@product.Dispatch
    axioms ProductBoundary ProductBoundary
    check_composition ProductBoundary ProductBoundary \
        Feelite.ProductReader.read@product.Boundary \
        Feelite.ProductReader.result \
        Feelite.ProductBoundary.calculated \
        Feelite.ProductBoundary.evaluated \
        Feelite.ProductBoundary.delivered \
        Feelite.ProductBoundary.fromWords@product.Boundary
    axioms RankDispatch RankDispatch
    check_composition RankDispatch RankDispatch \
        Feelite.ExtremaArguments.binding@extrema.Dispatch \
        Feelite.RankDispatch.modeSelection@extrema.Dispatch \
        Feelite.RankDispatch.modes@extrema.Dispatch \
        Feelite.RankDispatch.extrema@extrema.Dispatch \
        Feelite.RankDispatch.middle@extrema.Dispatch
    axioms ModeBoundary ModeBoundary
    check_composition ModeBoundary ModeBoundary \
        Feelite.ModeReader.scanned@extrema.Boundary \
        Feelite.ModeLayout.append@extrema.Boundary \
        Feelite.ModeBoundary.result@extrema.Boundary \
        Feelite.ModeBoundary.delivered@extrema.Boundary \
        Feelite.HostWarningMemory.charge_value Feelite.HostWarningMemory.retained
    axioms OrderEvaluation OrderEvaluation
    check_composition OrderEvaluation OrderEvaluation \
        Feelite.RankPublication.selected@extrema.Dispatch \
        Feelite.RankPublication.validated@extrema.Dispatch \
        Feelite.RankPair.calculated@extrema.Dispatch \
        Feelite.RankEvaluation.observed@extrema.Dispatch \
        Feelite.RankEvaluation.context@extrema.Dispatch \
        Feelite.RankEvaluation.basic@extrema.Dispatch \
        Feelite.RankSingle.calculated@extrema.Dispatch \
        Feelite.RankSingle.observed@extrema.Dispatch \
        Feelite.RankSingle.context@extrema.Dispatch \
        Feelite.RankSingle.basic@extrema.Dispatch \
        Feelite.RankSingle.ranked@extrema.Dispatch \
        Feelite.RankSingle.rankObserved@extrema.Dispatch \
        Feelite.RankSingle.rankContext@extrema.Dispatch \
        Feelite.RankSingle.rankBasic@extrema.Dispatch
    axioms ExtremaBoundary ExtremaBoundary
    check_composition ExtremaBoundary ExtremaBoundary \
        Feelite.ExtremaBoundary.scalar@extrema.Boundary \
        Feelite.ExtremaBoundary.numbers@extrema.Boundary \
        Feelite.ExtremaBoundary.texts@extrema.Boundary \
        Feelite.ExtremaBoundary.delivered@extrema.Boundary
    axioms SingleStddev SingleStddev
    check_composition SingleStddev SingleStddev \
        Feelite.SingleStddev.short@stddev.Dispatch \
        Feelite.SingleStddev.observed@stddev.Dispatch \
        Feelite.SingleStddev.context@stddev.Dispatch \
        Feelite.SingleStddev.basic@stddev.Dispatch

    axioms StddevEvaluation StddevEvaluation
    check_composition StddevEvaluation StddevEvaluation \
        Feelite.StddevEvaluation.published \
        Feelite.StddevEvaluation.observed \
        Feelite.StddevEvaluation.context \
        Feelite.StddevEvaluation.basic \
        Feelite.StddevEvaluation.publishedFromWords@stddev.Dispatch \
        Feelite.StddevEvaluation.observedFromWords@stddev.Dispatch \
        Feelite.StddevEvaluation.contextFromWords@stddev.Dispatch \
        Feelite.StddevEvaluation.basicFromWords@stddev.Dispatch
    axioms StddevBoundary StddevBoundary
    check_composition StddevBoundary StddevBoundary \
        Feelite.StddevBoundary.stored@stddev.Boundary \
        Feelite.StddevBoundary.calculated \
        Feelite.StddevBoundary.evaluated \
        Feelite.StddevBoundary.delivered \
        Feelite.StddevBoundary.fromWords@stddev.Boundary
    axioms StddevDispatch StddevDispatch
    check_composition StddevDispatch StddevDispatch \
        Feelite.StddevDispatch.selection@stddev.Dispatch \
        Feelite.StddevDispatch.dispatch@stddev.Dispatch \
        Feelite.StddevDispatch.short@stddev.Dispatch \
        Feelite.StddevDispatch.call@stddev.Dispatch
    axioms ProductDispatch ProductDispatch
    check_composition ProductDispatch ProductDispatch \
        Feelite.ProductDispatch.selection@product.Dispatch \
        Feelite.ProductDispatch.dispatch@product.Dispatch \
        Feelite.ProductDispatch.parts@product.Dispatch \
        Feelite.ProductDispatch.call@product.Dispatch
    axioms MeanDispatch MeanDispatch
    check_composition MeanDispatch MeanDispatch \
        Feelite.SumArguments.numericBinding@mean.Dispatch \
        Feelite.MeanDispatch.average@mean.Dispatch \
        Feelite.MeanDispatch.middle_selection@mean.Dispatch \
        Feelite.MeanDispatch.quotient@mean.Dispatch \
        Feelite.MeanDispatch.meanDispatch@mean.Dispatch \
        Feelite.MeanDispatch.medianDispatch@mean.Dispatch \
        Feelite.MeanDispatch.divisors@mean.Dispatch
    axioms SumDispatch SumDispatch
    check_composition SumDispatch SumDispatch \
        Feelite.SumArguments.called@sum.Dispatch \
        Feelite.SumArguments.refused@sum.Dispatch \
        Feelite.SumArguments.binding@sum.Dispatch \
        Feelite.SumDispatch.selection@sum.Dispatch \
        Feelite.SumDispatch.storage@sum.Dispatch \
        Feelite.SumDispatch.dispatch@sum.Dispatch
    axioms ProgramSum ProgramSum
    check_composition ProgramSum ProgramSum \
        Feelite.SumCost.charge@sum.Dispatch \
        Feelite.ProgramSum.observed@sum.Dispatch \
        Feelite.ProgramSum.context@sum.Dispatch \
        Feelite.ProgramSum.basic@sum.Dispatch
    axioms SingleAggregate SingleAggregate
    check_composition SingleAggregate SingleAggregate \
        Feelite.SingleAggregate.sum \
        Feelite.SingleAggregate.observed \
        Feelite.SingleAggregate.context \
        Feelite.SingleAggregate.basic \
        Feelite.SingleAggregate.sumFromWords@sum.Boundary \
        Feelite.SingleAggregate.observedFromWords@sum.Boundary \
        Feelite.SingleAggregate.contextFromWords@sum.Boundary \
        Feelite.SingleAggregate.basicFromWords@sum.Boundary

    axioms SumResult SumResult
    check_composition SumResult SumResult \
        Feelite.SumReader.read@sum.Boundary Feelite.SumReader.prepared \
        Feelite.SumReader.preparedFromWords@sum.Boundary \
        Feelite.SumBoundary.stored@sum.Boundary Feelite.SumBoundary.calculated \
        Feelite.SumBoundary.evaluate Feelite.SumBoundary.delivered \
        Feelite.SumBoundary.fromWords@sum.Boundary@sum.Kernel \
        Feelite.SumResult.pair Feelite.SumResult.observed \
        Feelite.SumResult.context Feelite.SumResult.basic \
        Feelite.SumResult.pairFromWords@sum.Boundary Feelite.SumResult.observedFromWords@sum.Boundary \
        Feelite.SumResult.contextFromWords@sum.Boundary Feelite.SumResult.basicFromWords@sum.Boundary
    check_bundles
    out="$parent/ExpressionProof"
    python3 -B "$here/prepare-expression.py" --linear-exact "$parent" "$out" >"$parent/expression-modules.txt" ||
        fail 'Cannot link the exact numeric expression'
    export LEAN_PATH="$out:$parent/LinearProof:$parent/ExactProof:$parent:$paths"
    compile_exact "$parent/expression-modules.txt"
    axioms ExactExpression ExactExpression
    check_composition ExactExpression ExactExpression \
        Feelite.ExactStack.copy@arithmetic.Dispatch Feelite.ExactStack.right_exact Feelite.ExactStack.finish Feelite.ExactStack.fixed_enter \
        Feelite.ExactStack.fixed_result Feelite.ExactStack.diagnostic \
        Feelite.ExactStack.classify Feelite.ExactStack.binary_step \
        Feelite.ExactStack.explanation Feelite.ExactStack.delivered Feelite.ExactStack.visit \
        Feelite.ExactStack.interpret Feelite.ExactStack.observed Feelite.ExactStack.expression@arithmetic.Dispatch

    check_bundles
    out="$parent/ProgramProof"
    python3 -B "$here/prepare-program.py" "$parent" "$out" >"$parent/program-modules.txt" ||
        fail 'Cannot link the public numeric calls'
    export LEAN_PATH="$out:$parent/LinearProgramProof:$parent/ExpressionProof:$parent/ExactProof:$parent:$paths"
    compile_modules "$parent/program-modules.txt"
    printf '%s\t%s\n' "$here" ProgramPremiseWitness >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms ProgramPremiseWitness ProgramPremiseWitness
    check_composition ProgramPremiseWitness ProgramPremiseWitness \
        Feelite.ProgramPremiseWitness.programTake_iff \
        Feelite.ProgramPremiseWitness.satisfiable \
        Feelite.ProgramPremiseWitness.wideReads_iff \
        Feelite.ProgramPremiseWitness.wideCopyValue_iff \
        Feelite.ProgramPremiseWitness.wideNewValue_iff \
        Feelite.ProgramPremiseWitness.wideGetMut_iff \
        Feelite.ProgramPremiseWitness.storeValue_iff \
        Feelite.ProgramPremiseWitness.cloneReturns_iff \
        Feelite.ProgramPremiseWitness.newReturns_iff \
        Feelite.ProgramPremiseWitness.reusable_iff \
        Feelite.ProgramPremiseWitness.storeReturnsAt_iff \
        Feelite.ProgramPremiseWitness.registeredSatisfiable
    axioms ProgramExact ProgramExact DivisionEvaluation
    check_composition ProgramExact ProgramExact \
        Feelite.ProgramProof.fresh Feelite.ProgramProof.limits_available Feelite.ProgramProof.create \
        Feelite.ProgramProof.started Feelite.ProgramProof.step_guard \
        Feelite.ProgramProof.fixed_host Feelite.ProgramProof.fixed_program Feelite.ProgramProof.host \
        Feelite.ProgramProof.label Feelite.ProgramProof.stamped Feelite.ProgramProof.returned \
        Feelite.ProgramProof.value_only Feelite.ProgramProof.execute Feelite.ProgramProof.computed \
        Feelite.ProgramProof.both Feelite.ProgramProof.signalled Feelite.ProgramProof.ongoing \
        Feelite.ProgramProof.observed@arithmetic.Dispatch Feelite.ProgramProof.context@arithmetic.Dispatch \
        Feelite.ProgramProof.basic@arithmetic.Dispatch \
        Feelite.ProgramDivision.result \
        Feelite.ProgramDivision.observed Feelite.ProgramDivision.context Feelite.ProgramDivision.basic \
        Feelite.ProgramDivision.observedFromWords@division.Dispatch Feelite.ProgramDivision.contextFromWords@division.Dispatch \
        Feelite.ProgramDivision.basicFromWords@division.Dispatch
    axioms ProgramEvaluator ProgramEvaluator
    check_composition ProgramEvaluator ProgramEvaluator \
        Feelite.ProgramProof.evaluator_new Feelite.ProgramProof.evaluator_evaluate
    check_bundles
    (
        out="$parent/IndexLinearProof"
        python3 -B "$here/prepare-index-public.py" "$parent" "$out" >"$parent/index-linear-modules.tsv" ||
            fail 'Cannot prepare the index proof layers'
        export LEAN_PATH="$out:$paths"
        compile_modules "$parent/index-linear-modules.tsv"
        for module in PointerPremiseWitness ProgramPremiseWitness IndexProgramPremiseWitness; do
            printf '%s\t%s\n' "$here" "$module"
        done >"$out/premise-witness-modules.tsv"
        compile_modules "$out/premise-witness-modules.tsv"
        axioms IndexProgramPremiseWitness IndexProgramPremiseWitness
        check_composition IndexProgramPremiseWitness IndexProgramPremiseWitness \
            Feelite.IndexProgramPremiseWitness.slotsTake_iff \
            Feelite.IndexProgramPremiseWitness.unsignedAbs_iff \
            Feelite.IndexProgramPremiseWitness.indexShared_iff \
            Feelite.IndexProgramPremiseWitness.satisfiable
        axioms IndexLinearTryFromPayload ExactArithmeticTryFromPayload
        axioms IndexLinearRepairTies ArithmeticCombine ArithmeticMultiply ArithmeticExchange
        axioms IndexSelection IndexSelection
        check_composition IndexSelection IndexSelection \
            Feelite.IndexSelection.selected Feelite.IndexSelection.selectedFromWords@indices.Boundary
        axioms IndexLinear IndexLinearExports
        check_composition_from IndexLinear IndexLinear IndexLinearExports \
            Feelite.IndexLowering.lowering@indices.Dispatch Feelite.IndexRun.receiver_missing@indices.Dispatch \
            Feelite.IndexRun.receiver_rejected@indices.Dispatch Feelite.IndexPreparedRun.selected_program@indices.Dispatch \
            Feelite.IndexPublic.context_selected@indices.Dispatch Feelite.IndexPublic.basic_selected@indices.Dispatch \
            Feelite.IndexPublic.index@indices.Dispatch Feelite.IndexPublic.host_selected@indices.Dispatch \
            Feelite.IndexPublic.literal_singleton
        check_bundles
    )
    (
        out="$parent/IntervalProgram"
        mkdir "$out" || fail 'Cannot create the interval public proof directory'
        python3 -B "$here/prepare-interval.py" --public "$parent" "$out" >"$out/interval-modules.tsv" ||
            fail 'Cannot prepare the interval public proofs'
        export LEAN_PATH="$out:$parent:$paths"
        compile_modules "$out/interval-modules.tsv"
        for module in ProgramPremiseWitness IntervalPremiseWitness; do
            printf '%s\t%s\n' "$here" "$module"
        done >"$out/premise-witness-modules.tsv"
        compile_modules "$out/premise-witness-modules.tsv"
        axioms IntervalPremiseWitness IntervalPremiseWitness
        check_composition IntervalPremiseWitness IntervalPremiseWitness \
            Feelite.IntervalPremiseWitness.unsignedAbs_iff \
            Feelite.IntervalPremiseWitness.satisfiable
        axioms IntervalProgramRepairTies NumberDomainCombine NumberDomainMultiply NumberDomainExchange
        axioms IntervalRows IntervalEndpoints IntervalLinearDispatch IntervalLinearRows
        axioms IntervalProgram IntervalLinearLoop IntervalLinearProgram
        check_composition_from IntervalRows IntervalRows 'IntervalEndpoints IntervalLinearDispatch IntervalLinearRows' \
            Feelite.IntervalOpen.opened Feelite.IntervalDispatch.beginFor@indices.Dispatch \
            Feelite.IntervalDispatch.source@indices.Dispatch Feelite.IntervalDispatch.named@indices.Dispatch \
            Feelite.IntervalDispatch.dispatch \
            Feelite.IntervalRows.initial@indices.Dispatch Feelite.IntervalRows.advance@indices.Dispatch \
            Feelite.IntervalRows.limit@indices.Dispatch Feelite.IntervalRows.complete@indices.Dispatch \
            Feelite.IntervalOpen.openedFromWords@indices.Dispatch Feelite.IntervalDispatch.dispatchFromWords@indices.Dispatch
        check_composition_from IntervalProgram IntervalProgram 'IntervalLinearLoop IntervalLinearProgram' \
            Feelite.IntervalLoop.program Feelite.IntervalProgram.context \
            Feelite.IntervalProgram.basic Feelite.IntervalLoop.programFromWords@indices.Dispatch \
            Feelite.IntervalProgram.contextFromWords@indices.Dispatch Feelite.IntervalProgram.basicFromWords@indices.Dispatch
        check_bundles
    )
    for family in Arithmetic Decimal; do
        out="$parent/${family}LinearProof"
        python3 -B "$here/prepare-arithmetic-families.py" "$parent" "$out" "$family" >"$parent/${family}-modules.tsv" ||
            fail "Cannot prepare the $family linear proof layers"
        export LEAN_PATH="$out:$parent/ProgramProof:$parent/LinearProgramProof:$parent/ExpressionProof:$parent/ExactProof:$parent:$paths"
        compile_modules "$parent/${family}-modules.tsv"
        if [[ "$family" == Decimal ]]; then
            printf '%s\t%s\n' "$here" DecimalProgramPremiseWitness >"$out/premise-witness-modules.tsv"
            compile_modules "$out/premise-witness-modules.tsv"
            axioms DecimalProgramPremiseWitness DecimalProgramPremiseWitness
            check_composition DecimalProgramPremiseWitness DecimalProgramPremiseWitness \
                Feelite.DecimalProgramPremiseWitness.slotsTake_iff \
                Feelite.DecimalProgramPremiseWitness.wideReads_iff \
                Feelite.DecimalProgramPremiseWitness.wideCopyValue_iff \
                Feelite.DecimalProgramPremiseWitness.arcClone_iff \
                Feelite.DecimalProgramPremiseWitness.contextSatisfiable \
                Feelite.DecimalProgramPremiseWitness.evaluationSatisfiable
            axioms DecimalCompile DecimalCompile
            check_composition DecimalCompile DecimalCompile Feelite.DecimalLine.literal@literals.Dispatch
            axioms DecimalEvaluation DecimalEvaluation
            check_composition DecimalEvaluation DecimalEvaluation \
                Feelite.DecimalLine.context@literals.Dispatch Feelite.DecimalLine.evaluated@literals.Dispatch
            check_bundles
        else
            axioms NestedArithmetic ArithmeticSource
            check_composition ArithmeticSource NestedArithmetic Feelite.NumberPadding.withoutPaddingReduced \
                Feelite.ExactNegation.padding Feelite.ExactNegation.negated \
                Feelite.NestedArithmetic.interrupted Feelite.NestedArithmetic.evaluated Feelite.NestedArithmetic.deliver \
                Feelite.NestedArithmetic.checked Feelite.NestedArithmetic.StepLimit.not_completed \
                Feelite.NestedArithmetic.context Feelite.NestedArithmetic.basic \
                Feelite.NestedArithmetic.unique Feelite.NestedArithmetic.locate Feelite.NestedArithmetic.source_room \
                Feelite.NestedArithmetic.sufficient Feelite.NestedArithmetic.source
            axioms ArithmeticLiteral LiteralSource
            check_composition LiteralSource ArithmeticLiteral Feelite.ArithmeticLiteral.convert \
                Feelite.ArithmeticLiteral.initial Feelite.ArithmeticLiteral.Captured.write \
                Feelite.ArithmeticLiteral.Captured.beyond Feelite.ArithmeticLiteral.Captured.outside \
                Feelite.ArithmeticLiteral.width Feelite.ArithmeticLiteral.point Feelite.ArithmeticLiteral.digit \
                Feelite.ArithmeticLiteral.pack Feelite.ArithmeticLiteral.last Feelite.ArithmeticLiteral.sequence \
                Feelite.ArithmeticLiteral.consume Feelite.ArithmeticLiteral.decision Feelite.ArithmeticLiteral.accept \
                Feelite.ArithmeticLiteral.atom Feelite.ArithmeticLiteral.recover Feelite.ArithmeticLiteral.spelled \
                Feelite.ArithmeticLiteral.expression
            check_bundles
        fi
    done
    out="$parent/OrderingProof"
    python3 -B "$here/prepare-ordering.py" --selected-stage "$parent" "$out" >"$parent/ordering-modules.tsv" ||
        fail 'Cannot prepare the ordering linear proof'
    export LEAN_PATH="$out:$parent/ProgramProof:$parent/LinearProgramProof:$parent/ExpressionProof:$parent/ExactProof:$parent:$paths"
    compile_modules "$parent/ordering-modules.tsv"
    printf '%s\t%s\n' "$here" OrderingProgramPremiseWitness >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms OrderingProgramPremiseWitness OrderingProgramPremiseWitness
    check_composition OrderingProgramPremiseWitness OrderingProgramPremiseWitness \
        Feelite.OrderingProgramPremiseWitness.programTake_iff \
        Feelite.OrderingProgramPremiseWitness.slotsTake_iff \
        Feelite.OrderingProgramPremiseWitness.satisfiable \
        Feelite.OrderingProgramPremiseWitness.wideReads_iff \
        Feelite.OrderingProgramPremiseWitness.wideCopyValue_iff \
        Feelite.OrderingProgramPremiseWitness.cloneReturns_iff \
        Feelite.OrderingProgramPremiseWitness.arcClone_iff \
        Feelite.OrderingProgramPremiseWitness.registeredSatisfiable
    axioms OrderingAnswers OrderingAnswers OrderingInputs
    check_composition OrderingInputs OrderingAnswers \
        Feelite.ProgramProof.projections Feelite.OrderingEvaluation.clone \
        Feelite.OrderingEvaluation.numeric_copy Feelite.OrderingEvaluation.host \
        Feelite.OrderingEvaluation.library Feelite.OrderingEvaluation.dispatch \
        Feelite.OrderingEvaluation.spelling Feelite.OrderingEvaluation.run \
        Feelite.OrderingEvaluation.source Feelite.OrderingEvaluation.value \
        Feelite.OrderingEvaluation.finish Feelite.OrderingEvaluation.evaluate_result \
        Feelite.OrderingEvaluation.host_with Feelite.OrderingEvaluation.prepared \
        Feelite.OrderingEvaluation.mismatch Feelite.OrderingEvaluation.unbound \
        Feelite.OrderingEvaluation.returned Feelite.OrderingEvaluation.observed \
        Feelite.OrderingEvaluation.context Feelite.OrderingEvaluation.answers \
        Feelite.OrderingEvaluation.values \
        Feelite.OrderingEvaluation.absent_left Feelite.OrderingEvaluation.absent_right \
        Feelite.OrderingEvaluation.literal_pair Feelite.OrderingEvaluation.host_pair \
        Feelite.OrderingEvaluation.null_absent Feelite.OrderingEvaluation.unavailable \
        Feelite.OrderingEvaluation.null_or_invalid Feelite.OrderingEvaluation.stopped \
        Feelite.OrderingEvaluation.schedule Feelite.OrderingEvaluation.steps \
        Feelite.OrderingEvaluation.rejected Feelite.OrderingInput.extend \
        Feelite.OrderingInput.slot_iff Feelite.OrderingInput.trace \
        Feelite.OrderingInput.agreement Feelite.OrderingInput.build \
        Feelite.OrderingInput.bindings@order.Dispatch
    axioms DeclaredComparison ComparisonBindings DeclaredComparison
    check_composition DeclaredComparison DeclaredComparison \
        Feelite.ComparisonCompile.fromTokens Feelite.ComparisonCompile.comparison@order.Dispatch
    axioms DeclarationCapacity DeclarationCapacity
    check_composition DeclarationCapacity DeclarationCapacity \
        Feelite.PrepareInput.declaration_charge Feelite.PrepareInput.constructed_names_fit
    axioms InputUpdate InputUpdate
    check_composition InputUpdate InputUpdate \
        Feelite.OrderingInput.set_undeclared Feelite.OrderingInput.set_refused Feelite.OrderingInput.set_stored
    check_bundles
    out="$parent/ProgramProof"
    export LEAN_PATH="$out:$parent/LinearProgramProof:$parent/ExpressionProof:$parent/ExactProof:$parent:$paths"
    axioms NumericToken NumericToken
    check_composition NumericToken NumericToken Feelite.NumericWidth.ascii_eq Feelite.NumericWidth.next Feelite.NumericWidth.ends \
        Feelite.NumericWidth.scanned Feelite.NumericWidth.piece Feelite.NumericWidth.longest \
        Feelite.NumericWidth.matched Feelite.NumericWidth.maximum Feelite.NumericWidth.range \
        Feelite.NumericWidth.number Feelite.TokenCursor.peek Feelite.TokenCursor.current \
        Feelite.TokenCursor.progress Feelite.TokenCursor.stay Feelite.TokenCursor.advance \
        Feelite.TokenCursor.bump Feelite.TokenCursor.eof Feelite.TokenCursor.number \
        Feelite.NumericLexer.cut Feelite.NumericLexer.noExponent Feelite.NumericLexer.nameStop \
        Feelite.NumericLexer.step Feelite.NumericLexer.atNumber Feelite.NumericLexer.next \
        Feelite.NumericLexer.literal Feelite.NumericLexer.exponentDigits Feelite.NumericLexer.scanned \
        Feelite.NumericLexer.width Feelite.NumericLexer.nameBounded Feelite.NumericLexer.exponentPart_eq \
        Feelite.NumericLexer.stops Feelite.NumericLexer.exponentStep Feelite.NumericLexer.exponent

    check_bundles
    out="$parent/PowerProgram"
    python3 -B "$here/prepare-power-program.py" "$parent" "$out" PowerEvaluation >"$parent/power-program-modules.txt" ||
        fail 'Cannot link the power evaluator with the public program'
    export LEAN_PATH="$out:$parent/LinearProgramProof:$parent:$paths"
    compile_modules "$parent/power-program-modules.txt"
    for module in StoragePremiseWitness CProgramPremiseWitness PowerProgramPremiseWitness; do
        printf '%s\t%s\n' "$here" "$module"
    done >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms StoragePremiseWitness StoragePremiseWitness
    axioms CProgramPremiseWitness CProgramPremiseWitness
    axioms PowerProgramPremiseWitness PowerProgramPremiseWitness
    check_composition PowerProgramPremiseWitness PowerProgramPremiseWitness \
        Feelite.PowerProgramPremiseWitness.stageAbsDiff_iff \
        Feelite.PowerProgramPremiseWitness.boundaryAbsDiff_iff \
        Feelite.PowerProgramPremiseWitness.satisfiable
    axioms PowerProgramRepairTies NumberDomainCombine NumberDomainMultiply NumberDomainExchange
    axioms PowerEvaluation PowerEvaluation
    check_composition PowerEvaluation PowerEvaluation \
        Feelite.ProgramProof.collect_empty Feelite.ProgramProof.returned_invalid \
        Feelite.ProgramProof.invalid_value Feelite.ProgramPower.compute Feelite.ProgramPower.result \
        Feelite.ProgramPower.observed Feelite.ProgramPower.context \
        Feelite.ProgramPower.basic Feelite.ProgramPower.observedFromWords@power.Dispatch \
        Feelite.ProgramPower.contextFromWords@power.Dispatch Feelite.ProgramPower.basicFromWords@power.Dispatch

    check_bundles
    out="$parent/EqualityProof"
    mkdir "$out" || fail 'Cannot isolate numeric equality'
    python3 -B "$here/prepare-equality.py" "$parent/BinaryCalls.lean" "$out/BinaryCalls.lean" ||
        fail 'Cannot link the equality boundary'
    cp "$here/extracted/EqualityCalls.lean" "$here/EqualityDispatch.lean" "$here/EqualityBoundary.lean" "$out/" ||
        fail 'Cannot prepare equality modules'
    printf '%s\n' EqualityCalls BinaryCalls EqualityDispatch EqualityBoundary >"$parent/equality-modules.txt"
    export LEAN_PATH="$out:$parent:$paths"
    compile_exact "$parent/equality-modules.txt"
    axioms EqualityBoundary EqualityBoundary
    check_composition EqualityBoundary EqualityBoundary \
        Feelite.EqualityBoundary.comparison@equality.Boundary \
        Feelite.EqualityBoundary.numbers@equality.Boundary \
        Feelite.EqualityBoundary.withNull@equality.Boundary \
        Feelite.EqualityBoundary.mismatch@equality.Boundary

    check_bundles
    out="$parent/EqualityProgram"
    python3 -B "$here/prepare-power-program.py" "$parent" "$out" ProgramEquality >"$parent/equality-program.txt" ||
        fail 'Cannot link the equality evaluator with the public program'
    export LEAN_PATH="$out:$parent/LinearProgramProof:$parent:$paths"
    compile_modules "$parent/equality-program.txt"
    printf '%s\t%s\n' "$here" ProgramPremiseWitness >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms ProgramPremiseWitness ProgramPremiseWitness
    check_composition_from EqualityProgramPremises ProgramPremiseWitness ProgramPremiseWitness \
        Feelite.ProgramPremiseWitness.programTake_iff \
        Feelite.ProgramPremiseWitness.satisfiable \
        Feelite.ProgramPremiseWitness.wideReads_iff \
        Feelite.ProgramPremiseWitness.wideCopyValue_iff \
        Feelite.ProgramPremiseWitness.wideNewValue_iff \
        Feelite.ProgramPremiseWitness.wideGetMut_iff \
        Feelite.ProgramPremiseWitness.storeValue_iff \
        Feelite.ProgramPremiseWitness.cloneReturns_iff \
        Feelite.ProgramPremiseWitness.newReturns_iff \
        Feelite.ProgramPremiseWitness.reusable_iff \
        Feelite.ProgramPremiseWitness.storeReturnsAt_iff \
        Feelite.ProgramPremiseWitness.registeredSatisfiable
    axioms EqualityProgramRepairTies NumberDomainCombine NumberDomainMultiply NumberDomainExchange
    axioms ProgramEquality ProgramEquality
    check_composition ProgramEquality ProgramEquality \
        Feelite.ProgramEquality.observed@equality.Dispatch \
        Feelite.ProgramEquality.context@equality.Dispatch \
        Feelite.ProgramEquality.basic@equality.Dispatch

    check_bundles
    out="$parent/ScalarCallProgram"
    python3 -B "$here/prepare-scalar-program.py" "$parent" "$out" \
        LinearProgramSingle LinearScalarEvaluation LinearProgramModulo LinearProgramRound LinearRootEvaluation \
        CProgramEntry LinearExpLogEvaluation SlotBinding \
        >"$parent/scalar-call-program.tsv" || fail 'Cannot prepare the linear scalar proofs'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/scalar-call-program.tsv"
    for module in StoragePremiseWitness CProgramPremiseWitness MeanScratchPremiseWitness ScalarCallPremiseWitness; do
        printf '%s\t%s\n' "$here" "$module"
    done >"$out/premise-witness-modules.tsv"
    compile_modules "$out/premise-witness-modules.tsv"
    axioms StoragePremiseWitness StoragePremiseWitness
    axioms CProgramPremiseWitness CProgramPremiseWitness
    axioms MeanScratchPremiseWitness MeanScratchPremiseWitness
    axioms ScalarCallPremiseWitness ScalarCallPremiseWitness
    check_composition ScalarCallPremiseWitness ScalarCallPremiseWitness \
        Feelite.ScalarCallPremiseWitness.satisfiable
    axioms RoundInput RoundInput
    check_composition RoundInput RoundInput \
        Feelite.IntegerProjection.project \
        Feelite.IntegerProjection.projectFromWords@indices.Boundary Feelite.RoundInput.argument \
        Feelite.RoundInput.argumentFromWords@indices.Boundary \
        Feelite.RoundInput.null_argument@rounding.Dispatch
    axioms SlotBinding SlotBinding
    check_composition SlotBinding SlotBinding Feelite.SlotBinding.bind \
        Feelite.SlotBinding.bindFromWords@indices.Dispatch
    axioms RootDispatch RootDispatch
    check_composition RootDispatch RootDispatch \
        Feelite.RootDispatch.dispatch@sqrt.Dispatch@explog.Dispatch \
        Feelite.RootDispatch.rejected@sqrt.Dispatch@explog.Dispatch \
        Feelite.RootDispatch.null_argument@sqrt.Dispatch@explog.Dispatch \
        Feelite.RootDispatch.negative@sqrt.Dispatch \
        Feelite.RootDispatch.nonnegative \
        Feelite.RootDispatch.evaluated \
        Feelite.RootDispatch.nonnegativeFromWords@sqrt.Dispatch \
        Feelite.RootDispatch.evaluatedFromWords@sqrt.Dispatch \
        Feelite.RootDispatch.same
    axioms ExpLogDispatch ExpLogDispatch
    check_composition ExpLogDispatch ExpLogDispatch \
        Feelite.ExpLogDispatch.log_invalid@explog.Dispatch \
        Feelite.ExpLogDispatch.logarithm@explog.Dispatch \
        Feelite.ExpLogDispatch.exponential@explog.Dispatch
    axioms ExpLogBoundary ExpLogBoundary
    check_composition ExpLogBoundary ExpLogBoundary \
        Feelite.ExpLogBoundary.stored@explog.Boundary \
        Feelite.ExpLogBoundary.logarithm \
        Feelite.ExpLogBoundary.exponential \
        Feelite.ExpLogBoundary.fromWords@explog.Boundary \
        Feelite.ExpLogBoundary.contracts \
        Feelite.ExpLogBoundary.outcomes@explog.Boundary \
        Feelite.ExpLogBoundary.same@explog.Boundary
    axioms ScalarEvaluation NumericBinding LinearScalarEvaluation LinearProgramModulo
    check_composition_from ScalarEvaluation ScalarEvaluation "LinearScalarEvaluation LinearProgramModulo" \
        Feelite.NumericBinding.pair@division.Dispatch@modulo.Dispatch@rounding.Dispatch \
        Feelite.NumericBinding.single@parity.Dispatch@sign.Dispatch \
        Feelite.NumericBinding.flexible@rounding.Dispatch \
        Feelite.ScalarEvaluation.observed \
        Feelite.ScalarEvaluation.context \
        Feelite.ScalarEvaluation.basic \
        Feelite.ScalarEvaluation.admission@division.Dispatch \
        Feelite.ScalarEvaluation.bound \
        Feelite.ScalarEvaluation.null_pair@division.Dispatch@modulo.Dispatch \
        Feelite.ScalarEvaluation.observedFromWords@division.Dispatch \
        Feelite.ScalarEvaluation.contextFromWords@division.Dispatch \
        Feelite.ScalarEvaluation.basicFromWords@division.Dispatch \
        Feelite.ScalarEvaluation.boundFromWords@division.Dispatch \
        Feelite.ProgramModulo.observed \
        Feelite.ProgramModulo.context \
        Feelite.ProgramModulo.basic \
        Feelite.ProgramModulo.observedFromWords@modulo.Dispatch \
        Feelite.ProgramModulo.contextFromWords@modulo.Dispatch \
        Feelite.ProgramModulo.basicFromWords@modulo.Dispatch
    axioms ProgramRound RoundComputation LinearProgramRound
    check_composition_from ProgramRound ProgramRound LinearProgramRound \
        Feelite.ProgramRound.nulls \
        Feelite.ProgramRound.nullsFromWords@rounding.Dispatch \
        Feelite.ProgramRound.observed \
        Feelite.ProgramRound.context \
        Feelite.ProgramRound.basic \
        Feelite.ProgramRound.observedFromWords@rounding.Dispatch \
        Feelite.ProgramRound.contextFromWords@rounding.Dispatch \
        Feelite.ProgramRound.basicFromWords@rounding.Dispatch
    axioms RootEvaluation LinearRootEvaluation
    check_composition_from RootEvaluation RootEvaluation LinearRootEvaluation \
        Feelite.RootEvaluation.observed \
        Feelite.RootEvaluation.context \
        Feelite.RootEvaluation.basic \
        Feelite.RootEvaluation.observedFromWords@sqrt.Dispatch \
        Feelite.RootEvaluation.contextFromWords@sqrt.Dispatch \
        Feelite.RootEvaluation.basicFromWords@sqrt.Dispatch
    axioms ExpLogEvaluation LinearExpLogEvaluation
    check_composition_from ExpLogEvaluation ExpLogEvaluation LinearExpLogEvaluation \
        Feelite.ExpLogEvaluation.logarithm \
        Feelite.ExpLogEvaluation.exponential \
        Feelite.ExpLogEvaluation.logarithmFromWords@explog.Dispatch \
        Feelite.ExpLogEvaluation.exponentialFromWords@explog.Dispatch
    axioms ProgramSingle SingleComputation LinearProgramSingle
    check_composition_from ProgramSingle ProgramSingle LinearProgramSingle \
        Feelite.ProgramSingle.negate \
        Feelite.ProgramSingle.nulls@parity.Dispatch@sign.Dispatch \
        Feelite.ProgramSingle.observed \
        Feelite.ProgramSingle.context \
        Feelite.ProgramSingle.basic \
        Feelite.ProgramSingle.negateFromWords@sign.Dispatch \
        Feelite.ProgramSingle.observedFromWords@parity.Dispatch@sign.Dispatch \
        Feelite.ProgramSingle.contextFromWords@parity.Dispatch@sign.Dispatch \
        Feelite.ProgramSingle.basicFromWords@parity.Dispatch@sign.Dispatch

    check_bundles
    out="$parent/StringNamedProgram"
    python3 -B "$here/prepare-string-program.py" --named "$parent" "$out" >"$parent/string-named-modules.tsv" ||
        fail 'Cannot link named string evaluation'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/string-named-modules.tsv"
    axioms ProgramStringNamed ProgramString
    check_composition_from ProgramStringNamed ProgramStringNamed ProgramString \
        Feelite.ProgramString.observed_named \
        Feelite.ProgramString.context_named \
        Feelite.ProgramString.basic_named

    check_bundles
    out="$parent/StringProgram"
    python3 -B "$here/prepare-string-program.py" "$parent" "$out" >"$parent/string-program-modules.tsv" ||
        fail 'Cannot link positional string evaluation'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/string-program-modules.tsv"
    axioms ProgramString ProgramString
    check_composition ProgramString ProgramString \
        Feelite.ProgramString.observed@text.Dispatch \
        Feelite.ProgramString.context@text.Dispatch \
        Feelite.ProgramString.basic@text.Dispatch

    check_bundles
    out="$parent/CountProgram"
    python3 -B "$here/prepare-count.py" "$parent" "$out" LinearProgramCount >"$parent/count-program.tsv" ||
        fail 'Cannot prepare the linear count proof'
    export LEAN_PATH="$out:$parent:$paths"
    compile_modules "$parent/count-program.tsv"
    axioms ProgramCount CountBinding CountDispatch LinearProgramCount
    check_composition_from ProgramCount ProgramCount LinearProgramCount \
        Feelite.CountBinding.valid@literals.Dispatch \
        Feelite.CountDispatch.run@literals.Dispatch \
        Feelite.ProgramCount.observed@literals.Dispatch \
        Feelite.ProgramCount.context@literals.Dispatch \
        Feelite.ProgramCount.prepared@literals.Dispatch

    check_bundles
)

python3 -B "$here/check-repair-ties.py" --final "$here" "$out" ||
    fail 'A compiled text reads the replaced mutable slice iterator instance'
[[ ! -s "$bundle_list" ]] || fail 'Registered bundles were not checked'
python3 -B "$here/check-trusted-paths.py" derived "$out" || fail 'Extractor records of the written modules differ'
python3 -B "$here/check-trusted-paths.py" check "$statement_reports" || fail 'Trusted library paths differ'
python3 -B "$here/check-operation-chains.py" "$checked_targets" || fail 'Operation chain evidence differs'

echo 'All Lean modules compiled, all axiom reports match, and the independent kernel checked every exported theorem.'
