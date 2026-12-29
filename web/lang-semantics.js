// Source lines refer to this exact lean-evm-lang revision. Examples are small
// independent inputs, never an evaluation of the displayed contract.
export const languageVersion = "d18e476a926c457847005134fb92c61876448164";

const terms = new Map();
const templates = new Map();
function entries(module, table = terms) {
  const path = `EvmLang/${module}.lean`;
  return (token, line, signature, summary, rule, example) => {
    table.set(token, Object.freeze({signature, summary, rule, example, path, line}));
  };
}

const value = entries("Values");
const octets = entries("Octets");
const layout = entries("Layout");
const op = entries("Primitives");
const machine = entries("Machine");
const check = entries("Check");
const codec = entries("Codec");
const fee = entries("Resources");
const native = entries("Native");

// Immutable bytes and the one shared buffer in a message.
value("overlay", 441, "overlay(base, start, data) → bytes",
  "从字节偏移 start 开始覆盖，偏移从 0 算起。返回新的字节串，原值不变，写到末尾以外时空隙补零。",
  "设 n = len(data)。n = 0 时直接返回 base，长度不变。否则长度为 max(len(base), start + n)，[start, start + n) 取 data，其余位置保留原字节，缺失处补 00。",
  'overlay(hex"112233", 1, hex"ff") → hex"11ff33"\noverlay(hex"aa", 3, hex"bb") → hex"aa0000bb"\noverlay(hex"aa", 3, hex"") → hex"aa"');
machine("buffer", 118, "buffer → bytes",
  "当前调用帧的共享字节串，初始为空。把它保存到局部变量后，后续写入不会改动已保存的快照。",
  "读取时取当前 memory 的全部字节。buffer = e 先求出 e 的字节值，再整体替换 memory，已计费的内存字数独立记录。",
  'buffer = hex"aa";\nlet x0 = buffer;\nbuffer = hex"bb";\nreturn x0 → hex"aa"');
value("buffer.view", 438, "buffer.view(start, count) → BufferView",
  "只记下共享缓冲区的起点和长度。等到调用或写日志时才使用当时的 buffer。",
  "结果是二元范围描述 (start, count)，对应 [start, start + count)。构造时不读字节、不扩容。用作输入时越界部分读作 00。",
  'buffer = hex"aabb";\nlet x0 = buffer.view(1, 2);\nbuffer = hex"ccdd"\n此时用 x0 作为输入 → hex"dd00"');
octets("slice_zero_padded", 20, "slice_zero_padded(xs, start, n) → bytes",
  "从偏移 start 读满 n 个字节。读到末尾后，右边缺几个字节就补几个 00。",
  "结果长 n。对每个 0 ≤ i < n，若 start + i < len(xs)，结果第 i 字节为 xs[start + i]，否则为 0。下标用自然数相加。",
  'slice_zero_padded(hex"aabb", 1, 3) → hex"bb0000"\nslice_zero_padded(hex"aabb", 2, 1) → hex"00"');
octets("slice", 25, "slice(xs, start, n) → bytes",
  "严格截取一段已有的字节。起点和整段长度都要在范围内。",
  "要求 start + n ≤ len(xs)，返回 xs[start, start + n)。即使 n = 0 也要检查起点。越界时求值卡住（stuck），不会自动触发 revert。",
  'slice(hex"aabb", 1, 1) → hex"bb"\nslice(hex"aabb", 1, 2) → stuck');
octets("slice_clamped", 17, "slice_clamped(xs, start, n) → bytes",
  "最多读 n 个字节，遇到末尾就停。起点越过末尾时得到空串。",
  "先丢掉前 start 个字节，再取最多 n 个。结果长度为 min(n, max(0, len(xs) − start))。",
  'slice_clamped(hex"aabb", 1, 3) → hex"bb"');
octets("with_bytes", 30, "with_bytes(xs, start, data) → bytes",
  "只覆盖已有字节，结果与原串等长。",
  "设 n = len(data)。要求 start + n ≤ len(xs)，否则求值卡住。用 data 替换 [start, start + n)，其余字节不变。",
  'with_bytes(hex"aabbcc", 1, hex"ff") → hex"aaffcc"');
value("with_byte", 447, "with_byte(xs, i, x) → bytes",
  "取数字的最低 8 位，替换已有的一个字节。",
  "要求 0 ≤ i < len(xs)。新串的第 i 字节为 x mod 256，其余位置与 xs 相同。",
  'with_byte(hex"1122", 0, 257) → hex"0122"');
value("byte_at", 452, "byte_at(xs, i) → uint256",
  "读出字节串中从 0 开始编号的第 i 个字节。",
  "要求 i < len(xs)。将该字节零扩展为 0 到 255 之间的数，越界时求值卡住。",
  'byte_at(hex"aaff", 1) → 255');
op("++", 88, "(xs ++ ys) → bytes", "把两段字节首尾相接。",
  "先放 xs，再放 ys。长度为 len(xs) + len(ys)，中间没有填充或长度字段。",
  '(hex"aa" ++ hex"00bb") → hex"aa00bb"');
op("append", 88, "append(xs, ys) → bytes", "把 ys 追加到 xs 末尾，得到新串。",
  "等价于 (xs ++ ys)，两个输入均保持原值。",
  'append(hex"aa", hex"bb") → hex"aabb"');
value("bytes.zeros", 424, "bytes.zeros(n) → bytes", "生成指定长度的全零字节串。",
  "将 256 位字 n 解释为无符号自然数，重复字节 00 共 n 次。",
  'bytes.zeros(3) → hex"000000"');
value("bytes.equal", 427, "bytes.equal(xs, ys) → bool", "比较两段字节是否完全相同。",
  "长度相等且对应字节逐一相等时为 true。前导零也参与比较。",
  'bytes.equal(hex"01", hex"0001") → false');
value("freeze", 437, "freeze(xs) → bytes", "保留当前字节值。",
  "对 bytes 的恒等运算。返回 xs 本身，不再通过 buffer 读取。",
  'freeze(hex"abcd") → hex"abcd"');
octets("snapshot_copy", 77, "snapshot_copy(xs, src, dst, n) → bytes",
  "先保存完整的源片段，再复制到目标区。两段重叠也只读旧值。",
  "源区与目标区都必须完整落在 xs 内。对 0 ≤ i < n，结果的 dst + i 位置取原始 xs[src + i]。",
  'snapshot_copy(hex"01020304", 0, 1, 3) → hex"01010203"');
octets("copy_forward", 104, "copy_forward(xs, src, dst, n) → bytes",
  "从前往后逐字节复制。两段重叠时，刚写入的值可能被下一步读到。",
  "两个区间都必须在范围内。从 i = 0 到 n − 1，每次从当前串读 src + i，再写 dst + i。",
  'copy_forward(hex"01020304", 0, 1, 3) → hex"01010101"');
value("view.read", 85, "view.read(xs, start, size, i, n) → bytes",
  "先在 xs 中划定一段窗口，再从窗口内的偏移 i 读取。",
  "要求 start + size ≤ len(xs) 且 i + n ≤ size。返回从 start + i 开始的 n 个字节。",
  'view.read(hex"aabbcc", 1, 2, 1, 1) → hex"cc"');
value("view.write", 89, "view.write(xs, start, size, i, data) → bytes",
  "只在指定窗口内覆盖，返回完整的新串。",
  "要求 start + size ≤ len(xs) 且 i + len(data) ≤ size。结果等于 with_bytes(xs, start + i, data)。",
  'view.write(hex"aabbcc", 1, 2, 1, hex"ff") → hex"aabbff"');

const word128 = `hex"${"00".repeat(31)}80"`;
layout("pack_bytes<uint8>", 139, "pack_bytes<uint8>(x) → bytes",
  "只把数值最低的一个字节写入结果。",
  "结果长度为 1，唯一的字节是 x mod 256。高于最低 8 位的部分会被丢弃。",
  'pack_bytes<uint8>(258) → hex"02"');
layout("unpack_bytes<uint8>", 154, "unpack_bytes<uint8>(xs) → uint256",
  "把一个字节读成 0 到 255 之间的数。",
  "要求 len(xs) = 1。将唯一的字节零扩展为 256 位，长度不合要求时求值卡住。",
  'unpack_bytes<uint8>(hex"ff") → 255');
layout("pack_bytes<uint256>", 149, "pack_bytes<uint256>(x) → bytes",
  "把一个数写成正好 32 个字节，高位在左。不足 32 字节时在左边补零。",
  "按大端序编码。对 0 ≤ i < 32，第 i 字节为 ⌊x / 256^(31 − i)⌋ mod 256。",
  `pack_bytes<uint256>(128) →\n${word128}`);
layout("unpack_bytes<uint256>", 154, "unpack_bytes<uint256>(xs) → uint256",
  "把整段 32 字节按高位在左的顺序读成一个数。",
  "要求 len(xs) = 32。结果为 Σᵢ xs[i] × 256^(31 − i)，i 从 0 到 31。多或少一个字节都会使求值卡住。",
  `unpack_bytes<uint256>(${word128})\n→ 128`);
value("evm.keccak256", 414, "evm.keccak256(xs) → bytes",
  "对整段字节计算 EVM 使用的 Keccak-256 摘要。可用 unpack_bytes<uint256> 把它读成槽号。",
  "返回 Keccak-256(xs) 的 32 字节大端表示。只处理给定字节，不加长度前缀，不读写存储。",
  'evm.keccak256(hex"") →\nhex"c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"');

entries("High")("evm64", 209, "evm64", "新调用的入口 gas 必须小于 2⁶⁴，这是默认设置。",
  "先判断 0 ≤ gas < 18446744073709551616。超出范围时拒绝执行，合约内没有额外条件或扣费。子调用沿用 EVM 的计费规则。",
  "gas = 18446744073709551615 → 接受\ngas = 18446744073709551616 → 拒绝");
entries("High")("unrestricted", 210, "unrestricted", "允许任意非负整数作为入口 gas。",
  "入口检查对所有自然数返回真。程序中的每个 @gas 仍按顺序检查，耗尽时照常发生异常。",
  "gas = 18446744073709551616 → 接受");
codec("ascii", 235, 'ascii"…" → bytes', "错误消息中能直接阅读的 ASCII 字节，双引号不属于消息。",
  "每个字符占一个字节，范围为 32 到 126。含双引号、反斜杠、@ 或非 ASCII 字符时，整段改用十六进制。",
  'ascii"BAD" → hex"424144"');
value("abi.error_copy_window", 440, "abi.error_copy_window(before, p, message, start, count) → bytes",
  "按 Error(string) 布局复制消息，再截取实际请求的字节。旧缓冲区里的尾部可能继续保留。",
  "从 p、p+4、p+36、p+68 依次写入选择器字、偏移 32、字节数和消息。只复制消息本身。各起点按 256 位回绕，区间连续，返回 [start, start+count)，缺失补零。",
  'abi.error_copy_window(buffer, 128, ascii"BAD", 128, 4) → hex"08c379a0"');
value("abi.error_words_window", 439, "abi.error_words_window(before, p, message, start, count) → bytes",
  "按 Error(string) 布局整字写入消息，最后一个字的剩余部分补零。",
  "依次写入选择器字、偏移 32、长度和消息。消息从 p+68 起按 32 字节写入。最后截取 [start, start+count)，地址可能与原有字段重叠。",
  'abi.error_words_window(buffer, 128, ascii"BAD", 196, 4) → hex"42414400"');

// Surface forms share the evaluator and source positions of their expansions.
const frame = entries("ErrorSyntax");
codec("@inline", 440, "@inline xN = value", "在定义处求值，在唯一使用处显示表达式。",
  "先执行右式及其计费，绑定只读局部值。下一表达式中的 @use 引用这个值。正文只展开一次，副作用和费用的先后顺序不变。",
  "@inline x0 = evm.callvalue();\n(1 + @use(x0)) → (1 + evm.callvalue())");
codec("@use", 909, "@use(xN)", "引用前一条可内联的局部绑定。",
  "执行时直接使用先前保存的值。阅读时嵌入定义的右式，原来的操作只执行一次。",
  "@inline x0 = evm.caller();\n@use(x0) → evm.caller()");
codec("set", 995, "set xA..xB = xC..xD", "把连续的一组局部值传给下一轮循环。",
  "两个范围长度相等且互不重叠，包含末端。按编号从小到大依次赋值，所有局部的可写性和类型仍由检查器验证。",
  "set x0..x2 = x3..x5 → x0 = x3, x1 = x4, x2 = x5");
frame("abi.cursor", 30, "abi.cursor(buffer) → uint256", "读取当前快照中 Solidity 约定的空闲空间指针。",
  "取 [64, 96) 的 32 字节，末尾缺失补零，按大端无符号数解码。不会假设它等于 128，也不保证它指向未用区域。",
  'abi.cursor(hex"") → 0');
value("abi.ceil32", 343, "abi.ceil32(n) → uint256", "把字节长度向上取整到 32 的倍数。",
  "先以 256 位字加 31，再做无符号整除和乘法。溢出按模 2²⁵⁶ 处理。",
  "abi.ceil32(33) → 64\nabi.ceil32(2²⁵⁶ − 1) → 0");
value("abi.dynamic_size", 346, "abi.dynamic_size(n) → uint256", "计算长度字与补齐后内容合计占用的字节数。",
  "结果是 32 + abi.ceil32(n)，加法按模 2²⁵⁶ 计算。它本身不申请空间。",
  "abi.dynamic_size(4) → 64\nabi.dynamic_size(33) → 96");
value("storage.bytes_length", 337, "storage.bytes_length(word) → uint256", "从 Solidity 存储头解出 bytes 或 string 的字节数。",
  "最低位为 0 时取 (word & 255) / 2，否则取 word / 2。保留旧编译器对异常编码的处理，操作本身只读取传入的字。",
  "storage.bytes_length(0x57455448…0008) → 4\nstorage.bytes_length(0x51) → 40");
frame("abi.error_copy", 42, "abi.error_copy(buffer, message) → bytes", "构造 Error(string) 的返回数据，按实际消息长度复制。",
  "由游标取得基址，写入选择器、偏移、长度和消息，再重读游标。按实际起点和长度返回字节，末尾可能保留旧数据。展开资源可逐项查看费用。",
  '游标为 128 且其余字节全零时\nabi.error_copy(buffer, ascii"BAD") → 100 字节，以 0x08c379a0 开头');
frame("abi.error_words", 42, "abi.error_words(buffer, message) → bytes", "构造 Error(string) 的返回数据，消息按整字写入。",
  "消息末尾补零到 32 的倍数。选择器、偏移、长度和各数据字保留原始写入顺序。返回长度根据重读游标计算。",
  '游标为 128 时\nabi.error_words(buffer, ascii"BAD") → 100 字节，最后 29 字节为零');
frame("@frame", 42, "@frame(xN)", "一个可还原成完整表达式的错误编码过程。xN 是第一个临时值。",
  "按各角色之前的 @gas 顺序计费。解析后恢复每个地址计算、游标重读和最终撤销，检查全部操作数与收费点。",
  "@frame(x7) → 第一个局部 x7 保存编码起点");
for (const [name, rule, example] of [
  ["@base", "读取原字节快照的游标，得到编码起点 p。", "游标为 128 → p = 128"],
  ["@arg", "选择器后面第一个 32 字节字段的起点，等于 p + 4。", "p = 128 → 132"],
  ["@size", "动态字符串长度字的起点，等于 p + 36。", "p = 128 → 164"],
  ["@data", "消息字节的起点，等于 p + 68。", "p = 128 → 196"],
  ["@reload", "按全部写入后的快照重新读取游标，得到实际返回起点 q。", "p = 60 时偏移字覆盖游标 → q = 32"],
  ["@delta", "整字写入时，以 256 位字计算 p − q。", "p = q → 0"],
  ["@length", "把编码的末地址减去重读后的游标，得到撤销数据的实际长度。", "p = q 且消息占一个整字 → 100"]
]) frame(name, 42, name, rule, "这是 @frame 的一步。地址加减按模 2²⁵⁶ 计算，之前的各次 @gas 仍按顺序检查。", example);

// Names, scopes and control flow.
codec("evm-lang", 1036, "evm-lang osaka message evm64", "正式文本的固定首行，声明用哪套规则执行。",
  "解析器先检查消息类型和入口 gas 策略，随后读取可选代码、函数声明和主表达式。阅读视图省略首行。",
  "evm-lang osaka message evm64\nstop → 普通入口成功结束");
machine("osaka", 27, "evm-lang osaka message evm64", "选择 Osaka 版本的 EVM 规则。",
  "初始化时把执行环境的 fork 设为 Osaka，该版本决定原生操作的行为与费用。",
  "普通入口有 100 gas 时，evm.gas() → 98");
machine("message", 69, "evm-lang osaka message evm64", "这份程序描述一次消息执行，期间可以调用其他合约。",
  "用给定环境、账户、子状态和 gas 初始化调用帧。入口命中预编译时优先执行预编译，否则进入主表达式。",
  '普通入口执行 return hex"42" → 成功返回一个字节 42');
codec("@code", 1040, '@code(hex"…")', "给当前帧提供代码字节，供程序作为数据读取。",
  "解析出的字节成为执行环境中的 code，省略时为空。当前帧从主表达式执行，evm.code() 和 evm.codesize() 可读取该字段。",
  '@code(hex"600100")\n普通入口的 evm.codesize() → 3');
entries("Hex")("hex", 24, 'hex"…" → bytes', "用十六进制写一串字节，两个字符表示一个字节。前导零会保留。",
  "每对小写十六进制数位 a、b 解码为 16 × a + b。字符数必须为偶数，允许空串。",
  'hex"00ff" → [0, 255]\nhex"" → 空字节串');
layout("uint256", 11, "uint256", "EVM 的一个字，宽 256 位，正好是 32 字节。",
  "无符号范围为 0 到 2^256 − 1。普通加、减、乘都只保留低 256 位。",
  "(0 - 1) → 2^256 − 1");
codec("int256", 743, "int256(n)", "把一个十进制有符号整数写成 256 位补码。",
  "要求 −2^255 ≤ n < 2^255。位模式为 n mod 2^256，有符号比较要用 evm.slt 等操作。",
  "evm.slt(int256(-1), 0) → 1");
layout("bytes", 14, "bytes", "长度可变的不可变字节串。",
  "值是有序的 8 位无符号数列表，下标从 0 开始。作为字节布局里的动态字段时必须放在末尾。",
  'len(hex"0001") → length(2)');
layout("bool", 13, "bool", "条件用的布尔值，只有 true 和 false 两种。",
  "if 和 unless 接受 bool。数字与布尔值分属不同类型，判断一个数非零要写 (x0 != 0)。",
  "(3 != 0) → true");
codec("true", 824, "true → bool", "布尔值真。",
  "作为条件时，if 选择第一支，unless 跳过块。",
  "if true { 1 } else { 0 } → 1");
codec("false", 825, "false → bool", "布尔值假。",
  "作为条件时，if 选择 else 分支，unless 执行块。",
  "if false { 1 } else { 0 } → 0");
layout("unit", 23, "unit", "操作正常完成，却没有需要携带的数据。",
  "唯一的值是 ()。赋值等操作产生一个 unit，随后可以执行下一句。",
  "mut x0 = 1;\nx0 = 2 → ()");
codec("never", 136, "never", "这个表达式没有正常返回到下一句的结果。",
  "类型列表为空。分支合并时它不贡献结果类型，loop -> never 不接受 break 值。",
  'return hex"aa" → 结束调用帧，后续语句不会执行');
layout("BufferView", 19, "BufferView", "共享缓冲区中一段范围的描述。",
  "它保存两个 uint256，分别为字节偏移和字节数量。使用时才访问当前 buffer。",
  "buffer.view(64, 32) → 范围 [64, 96)");
layout("CallResult", 22, "CallResult", "把一次调用返回的成功标志和完整数据一起保存。",
  "一个名字绑定 (bool, bytes) 时得到此快照。reply.success 和 reply.data 可分别取出两个分量。",
  'reply.data(reply_literal(false, hex"aa")) → hex"aa"');
machine("let", 144, "let x0 = value", "先算出右边的值，给它一个只读的局部名字。后面引用这个名字会复用已算好的值。",
  "右侧只求值一次，按位置绑定到当前块余下部分，离开作用域时移除。单个名字可把 (bool, bytes) 整体保存为 CallResult。",
  "let x0 = 4;\n(x0 + x0) → 8");
check("mut", 79, "mut x0 = value", "声明可以再次赋值的名字。mut buffer 声明当前帧共享的字节串。",
  "右侧给出初值与类型。后续赋值必须保持类型一致，内层同名绑定会暂时遮住外层绑定。",
  "mut x0 = 4;\nx0 = (x0 + 1);\nx0 → 5");
machine("=", 151, "name = value", "先计算右侧，再把结果绑定到左侧的名字。",
  "let 或 mut 引入新绑定。单独赋值替换最近的同名可写绑定，buffer 赋值替换整段字节，两种赋值都得到 ()。",
  "mut x0 = 1;\nx0 = (x0 + 2);\nx0 → 3");
machine("_", 149, "let (x0, _) = pair", "占用一个结果位置，但不为它起名字。",
  "右边仍会完整执行。按位置配对后，带 _ 的分量不进入局部环境。",
  'let (x0, _) = (true, hex"aa");\nx0 → true');
machine("if", 159, "if cond { a } else { b }", "先看条件，只执行选中的分支。整个 if 也能算出一个值。",
  "cond 必须为 bool。true 时求值 a，false 时求值 b，省略 else 时 b 为 ()。两个正常返回的分支必须同型。",
  "if (3 < 4) { 1 } else { 0 } → 1");
machine("else", 159, "if cond { a } else { b }", "条件为假时走这里。",
  "cond = false 时只求值 b，以它的结果作为整个条件表达式的结果。未选中的分支不会执行或计费。",
  "if (3 == 4) { 1 } else { 0 } → 0");
codec("unless", 931, "unless cond { body }", "条件不成立才执行花括号里的内容。常用于检查失败时回退。",
  "等价于 if cond { () } else { body }。cond 只求值一次，为 true 时跳过 body，为 false 时执行 body。",
  'x0 = 0 时，unless (x0 != 0) { revert hex"" }\n→ 执行 revert，回退数据为空');
machine("loop", 204, "loop -> T { body }", "重复执行循环体。break 带出的值就是整个循环的结果。",
  "循环体正常结束或遇到 continue 就开始下一轮。break 必须给出声明的结果类型 T，T 也可以是元组。",
  "loop -> uint256 { break 7 } → 7");
codec("->", 134, "loop -> T / fn f0(…) -> T", "箭头后面写的是结果类型，括号里可以列出多个结果。",
  "函数体末尾的值或循环 break 给出的值必须符合声明的类型。阅读视图省略 -> unit 与 -> never。",
  "loop -> (uint256, bool) { break (7, true) } → (7, true)");
machine("break", 186, "break value", "结束最近一层循环，把 value 交给循环外的代码。",
  "先计算 value，逐层退出内层作用域，在最近的循环边界返回这些值。不能跨出函数。",
  "let x0 = loop -> uint256 { break 9 };\nx0 → 9");
machine("continue", 133, "continue", "跳过本轮余下部分，进入最近一层循环的下一轮。",
  "退出本轮的局部作用域，保留对外层变量的赋值。while 会重新检查条件，for 会进入下一个下标。",
  "for x0 in 0..<3 { continue } → 依次经过 0、1、2，结果为 ()");
machine("while", 128, "while cond { body }", "每轮开始时先检查条件，条件为假就退出。",
  "等价于反复执行 if cond { body } else { break () }。正常退出时结果为 ()。",
  "mut x0 = 0;\nwhile (x0 < 2) { x0 = (x0 + 1) };\nx0 → 2");
machine("for", 205, "for x0 in 0..<n { body }", "从 0 开始循环，直到下标达到上界。",
  "上界 n 只求值一次。每轮将只读下标绑定为当前 i，依次取 0 ≤ i < n，正常结束时结果为 ()。",
  "for x0 in 0..<3 { () } → x0 依次取 0、1、2");
terms.set("in", terms.get("for"));
terms.set("..<", terms.get("for"));
machine("tuple", 123, "tuple(x)", "把单个值写成单元素元组。",
  "按从左到右的顺序求各分量的值。单元素写 tuple(x)，多个元素直接写 (x, y)。",
  "let x0 = tuple(4);\nx0 → 4");
machine("build_bytes", 172, "build_bytes x0 = init { body } → bytes", "用一个局部可写的字节串逐步构造结果。",
  "先求值 init，把结果绑定给局部变量 x0。块正常结束时取 x0 的最终值并移除这个绑定。",
  'build_bytes x0 = hex"aa" { x0 = append(x0, hex"bb") } → hex"aabb"');
check("fn", 151, "fn f0(args) -> T { body }", "声明一个函数，函数体最后一个表达式给出结果。",
  "函数只以显式参数为输入，可用局部变量、纯运算和已声明函数。不能读取消息环境、发起外部调用或退出调用帧。",
  "fn f0(x0: uint256) -> uint256 { (x0 + 1) }\nf0(4) → 5");

// Infix comparisons yield bool. EVM signed comparisons yield a word.
op("+", 56, "(a + b) → uint256", "把两个数相加，溢出的高位丢掉。",
  "结果为 (a + b) mod 2^256。", "(64 + 32) → 96\n(evm.not(0) + 1) → 0");
op("-", 57, "(a - b) → uint256", "从左边减去右边。减到 0 以下会从最大值开始倒数。",
  "结果为 (a − b) mod 2^256。", "(36 - 4) → 32\n(0 - 1) → 2^256 − 1");
op("*", 58, "(a * b) → uint256", "相乘后保留最低 256 位。",
  "结果为 (a × b) mod 2^256。", "(3 * 32) → 96");
op("/", 59, "(a / b) → uint256", "按无符号整数相除，舍去小数部分。",
  "b ≠ 0 时返回 ⌊a / b⌋，b = 0 时返回 0。", "(7 / 2) → 3\n(7 / 0) → 0");
op("%", 60, "(a % b) → uint256", "求无符号整数相除后的余数。",
  "b ≠ 0 时返回 a − b × ⌊a / b⌋，b = 0 时返回 0。", "(7 % 3) → 1");
op("&", 62, "(a & b) → uint256", "按位与，常用掩码只留下感兴趣的位。",
  "每一位在两个输入的对应位都为 1 时才是 1。与 255 做按位与会保留最低 8 位。",
  "(258 & 255) → 2");
op("|", 63, "(a | b) → uint256", "按位或，合并两边置为 1 的位。",
  "任一输入的第 i 位为 1，结果第 i 位就为 1，否则为 0。", "(8 | 3) → 11");
op("^", 64, "(a ^ b) → uint256", "按位异或，可以用来翻转指定的位。",
  "两边的第 i 位不同时，结果第 i 位为 1，相同时为 0。", "(7 ^ 3) → 4");
op("<<", 65, "(x << n) → uint256", "把 x 向左移动 n 位，低位补零。",
  "n < 256 时结果为 (x × 2^n) mod 2^256，n ≥ 256 时为 0。", "(3 << 8) → 768");
op(">>", 66, "(x >> n) → uint256", "把 x 向右移动 n 位，高位补零。右移 224 位可以取出一个字的最高 4 字节。",
  "按无符号数计算 ⌊x / 2^n⌋。n ≥ 256 时结果为 0。", "(769 >> 8) → 3");
op("==", 74, "(a == b) → bool", "判断两个数是否相等。",
  "两个 256 位字的每一位都相同时返回 true，否则返回 false。", "(4 == 4) → true");
op("!=", 75, "(a != b) → bool", "判断两个数是否不同，常用来检查非零条件。",
  "两个 256 位字只要有一位不同就返回 true，相同则返回 false。", "(3 != 0) → true\n(0 != 0) → false");
op("<", 76, "(a < b) → bool", "检查左边是否严格小于右边。",
  "按无符号数比较，a < b 时为 true，相等或更大时为 false。", "(3 < 4) → true\n(4 < 4) → false");
op(">", 77, "(a > b) → bool", "检查左边是否严格大于右边。",
  "按无符号数比较，a > b 时为 true，相等或更小时为 false。", "(4 > 3) → true");
value("<=", 411, "(a <= b) → bool", "检查左边是否小于或等于右边。",
  "按无符号数比较，a ≤ b 时为 true，否则为 false。", "(4 <= 4) → true");
value(">=", 412, "(a >= b) → bool", "检查左边是否大于或等于右边。",
  "按无符号数比较，a ≥ b 时为 true，否则为 false。", "(3 >= 4) → false");
value("!", 408, "!(b) → bool", "把布尔条件取反。",
  "true 变为 false，false 变为 true。", "!(false) → true");
machine("&&", 125, "(a && b) → bool", "短路与。左侧只求值一次。为假时返回 false，为真时才求右侧并使用其结果。",
  "只有 a 为 true 才会执行右侧的 revert，包括计算回滚数据。外层 @gas 在判断前检查，跳过右侧也会跳过右侧的 @gas。支付失败会先触发 OutOfGas。",
  '(false && true) → false\n(true && revert hex"") → 回滚');
machine("||", 126, "(a || b) → bool", "短路或。左侧只求值一次。为真时返回 true，为假时才求右侧并使用其结果。",
  "只有 a 为 false 才会执行右侧的 revert，包括计算回滚数据。外层 @gas 在判断前检查，跳过右侧也会跳过右侧的 @gas。支付失败会先触发 OutOfGas。",
  '(true || false) → true\n(false || revert hex"") → 回滚');
op("evm.exp", 61, "evm.exp(a, b) → uint256", "求 a 的 b 次方，保留低 256 位。",
  "结果为 a^b mod 2^256。指数为 0 时结果为 1，包括 0^0。", "evm.exp(2, 8) → 256\nevm.exp(2, 256) → 0");
op("evm.not", 97, "evm.not(x) → uint256", "翻转整整 256 位，每位的 0 和 1 互换。",
  "结果为 2^256 − 1 − x。", "evm.not(0) → 2^256 − 1");
value("evm.iszero", 413, "evm.iszero(x) → uint256", "把一个数是否为零转换成数字标志。",
  "x = 0 时返回数字 1，否则返回数字 0。", "evm.iszero(0) → 1");
op("evm.addmod", 99, "evm.addmod(a, b, n) → uint256", "先完整相加，再对 n 取余。",
  "n ≠ 0 时返回 (a + b) mod n，中间和不截断到 256 位。n = 0 时返回 0。",
  "evm.addmod(7, 6, 5) → 3");
op("evm.mulmod", 100, "evm.mulmod(a, b, n) → uint256", "先完整相乘，再对 n 取余。",
  "n ≠ 0 时返回 (a × b) mod n，中间积不截断到 256 位。n = 0 时返回 0。",
  "evm.mulmod(7, 6, 5) → 2");
op("evm.byte", 67, "evm.byte(i, x) → uint256", "从一个 32 字节的数里取出一个字节。最高字节的编号为 0。",
  "i < 32 时取 ⌊x / 256^(31 − i)⌋ mod 256，否则返回 0。", "evm.byte(31, 258) → 2");
op("evm.clz", 98, "evm.clz(x) → uint256", "从最高位开始数有几个连续的零位。",
  "x = 0 时返回 256，否则返回 255 − ⌊log₂ x⌋。", "evm.clz(1) → 255");
op("evm.sdiv", 68, "evm.sdiv(a, b) → uint256", "按有符号数相除，商向零取整。",
  "两个字都按 256 位补码解释。除数为 0 时结果为 0，否则取向零截断的商 mod 2^256。",
  "evm.sdiv(int256(-7), 2) → 2^256 − 3（即 −3）");
op("evm.smod", 69, "evm.smod(a, b) → uint256", "有符号取余，非零余数与被除数同号。",
  "按补码解释 a、b。b ≠ 0 时取 sign(a) × (|a| mod |b|) 的 256 位补码，b = 0 时返回 0。",
  "evm.smod(int256(-7), 3) → 2^256 − 1（即 −1）");
op("evm.sar", 70, "evm.sar(n, x) → uint256", "带符号右移，左边补符号位。第一个参数是移位数。",
  "把 x 按补码解释为 s，结果为 ⌊s / 2^n⌋ 的 256 位补码。n ≥ 256 时负数得到全 1，非负数得到 0。",
  "evm.sar(1, int256(-3)) → 2^256 − 2（即 −2）");
op("evm.slt", 71, "evm.slt(a, b) → uint256", "把两个字当成有符号数，判断左边是否更小。结果是数字 1 或 0。",
  "按 256 位补码解释，最高位为 1 的字先减去 2^256。若转换后 a < b 则返回 1，否则返回 0。",
  "evm.slt(int256(-1), 0) → 1\n(int256(-1) < 0) → false");
op("evm.sgt", 72, "evm.sgt(a, b) → uint256", "把两个字当成有符号数，判断左边是否更大。结果是数字 1 或 0。",
  "按 256 位补码解释，最高位为 1 的字先减去 2^256。若转换后 a > b 则返回 1，否则返回 0。",
  "evm.sgt(0, int256(-1)) → 1");
op("evm.signextend", 73, "evm.signextend(i, x) → uint256", "将 x 的低 i + 1 个字节当成有符号数，向高位扩展符号。",
  "i < 31 时保留第 0 到 8i + 7 位，更高位都填第 8i + 7 位的值。i ≥ 31 时返回 x。",
  "evm.signextend(0, 255) → 2^256 − 1");

// Native.lean maps the language names to the pinned Osaka operations.
native("evm.address", 24, "evm.address() → uint256", "当前调用帧所使用的账户地址。",
  "返回执行环境的 address，将 160 位地址零扩展到 256 位。委托调用沿用发起方的账户上下文。",
  "当前账户地址为 90 时，evm.address() → 90");
native("evm.balance", 25, "evm.balance(target) → uint256", "读取指定账户的原生币余额，单位为 wei。",
  "用 target 的低 160 位查当前账户表。成功时把该地址标为已访问并返回 balance，空账户余额为 0。",
  "账户 90 有 7 wei 时，evm.balance(90) → 7");
native("evm.origin", 26, "evm.origin() → uint256", "读取整笔交易最初的发起者地址。",
  "返回执行环境的 origin，嵌套调用沿用同一个 origin。地址以 256 位字表示。",
  "地址 70 发起交易，经 80 调用 90，帧 90 的 evm.origin() → 70");
native("evm.caller", 27, "evm.caller() → uint256", "当前调用帧看到的调用者地址，对应 msg.sender。",
  "返回执行环境的 caller，零扩展到 256 位。普通 CALL 使用上一帧地址，DELEGATECALL 继承上一帧的 caller。",
  "地址 70 调用 80，再由 80 普通调用 90，帧 90 的 evm.caller() → 80");
native("evm.callvalue", 28, "evm.callvalue() → uint256", "读取这次调用附带的原生币金额，单位为 wei。",
  "返回执行环境的 weiValue。普通 CALL 取传入金额，STATICCALL 为 0，DELEGATECALL 继承上一帧的值。",
  "这次调用附带 5 wei 时，evm.callvalue() → 5");
native("abi.head", 226, "abi.head(i) → uint256", "从选择器后开始计数，读取参数区编号为 i 的字，从 0 开始。",
  "从字节 4 + 32 × i 起读 32 字节，右侧缺失补零。偏移必须能装入 256 位。静态元组可能占多个字，动态参数的头部通常是相对偏移。",
  "abi.head(2) → 读取字节区间 [68, 100)\n若只剩字节 01，结果为 2²⁴⁸");
native("abi.element", 230, "abi.element(data, i) → uint256", "按 32 字节步长读取数组第 i 个字。data 指向元素区起点，已跳过长度字。",
  "偏移为 (data + 32 × i) mod 2²⁵⁶。从调用数据读一个大端字，右侧补零。数组边界由程序中的检查保证，操作本身不验证长度。",
  "abi.element(100, 2) → 读取 [164, 196)\n若该范围完全在调用数据之外，结果为 0");
native("abi.field", 230, "abi.field(base, i) → uint256", "读取相对记录起点偏移 i 个字的位置。静态数组也能使用这种布局。",
  "从 (base + 32 × i) mod 2²⁵⁶ 处读取调用数据中的大端字，右侧缺失补零。i 是字序号，不能据此推断原始字段名。",
  "abi.field(68, 1) → 读取 [100, 132)");
value("bool.word", 495, "bool.word(test) → uint256", "把条件的真假转换成能参与整数运算的字。",
  "要求输入为 bool。true 得到 1，false 得到 0。分支条件本身可以直接使用布尔值。",
  "bool.word((3 < 4)) → 1\nbool.word(false) → 0");
value("cast<address>", 331, "cast<address>(x) → uint256", "只取低 160 位。常用于从 ABI 参数或哈希中提取地址。",
  "结果为 x 与 (2¹⁶⁰ − 1) 的按位与。高位非零时也截断，不进行 ABI 填充检查。",
  "cast<address>(0x10000000000000000000000000000000000000007) → 7");
native("evm.calldataload", 29, "evm.calldataload(start) → uint256",
  "从本次调用的输入中读 32 个字节，右边缺失的部分补零，最后按大端序转成数。",
  "结果等于 unpack_bytes<uint256>(slice_zero_padded(evm.calldata(), start, 32))。start 是从 0 开始的字节偏移。",
  '输入为 hex"abcd" 时\nevm.calldataload(1) → 205 × 2^248\nevm.calldataload(2) → 0');
native("evm.calldatasize", 30, "evm.calldatasize() → uint256", "本次调用输入共有多少个字节，函数选择器也计入长度。",
  "读取当前帧 calldata 的字节数并转为 uint256。空输入长度为 0。",
  '输入为 hex"a9059cbb" 时，evm.calldatasize() → 4');
native("evm.codesize", 31, "evm.codesize() → uint256", "读取当前帧代码的字节长度。",
  "结果为执行环境中 code 的字节数。主表达式使用文档 @code 提供的代码数据。",
  '@code(hex"600100") → evm.codesize() 为 3');
native("evm.extcodesize", 33, "evm.extcodesize(target) → uint256", "读取指定账户存有多少字节的代码。",
  "以 target 的低 160 位查询账户表。成功时标记已访问并返回 code 的字节数。长度为 0 不能单独判定账户类别。",
  '账户 90 的代码为 hex"600100" 时，evm.extcodesize(90) → 3');
native("evm.extcodehash", 34, "evm.extcodehash(target) → uint256", "读取指定账户的代码哈希。",
  "取低 160 位为地址，成功时标为已访问。若 nonce、余额和代码长度全为 0 则返回 0，否则返回代码的 Keccak-256 哈希字。",
  "账户 90 为空账户时，evm.extcodehash(90) → 0");
native("evm.returndatasize", 35, "evm.returndatasize() → uint256", "最近一次交互留下的完整返回数据有多少字节。",
  "结果为当前帧 returnData 的字节数，初始为 0。输出窗口只限制写回量，回退数据也计入返回长度。",
  '子调用返回 hex"aabbcc"，只写回 1 字节 → evm.returndatasize() 为 3');
native("evm.blockhash", 36, "evm.blockhash(n) → uint256", "按给定区块高度查询区块哈希。",
  "直接取当前环境的 header.blockHash(n)，结果由提供给解释器的区块查询函数决定。",
  "若输入环境将高度 12 映射为 34，evm.blockhash(12) → 34");
native("evm.selfbalance", 43, "evm.selfbalance() → uint256", "读取当前账户的原生币余额，单位为 wei。",
  "从当前账户表中取执行环境 address 对应的 balance。",
  "当前账户余额为 8 wei 时，evm.selfbalance() → 8");
native("evm.blobhash", 45, "evm.blobhash(i) → uint256", "按下标读取本次交易携带的 blob 版本化哈希。",
  "从当前环境的 blobVersionedHashes 数组取第 i 项，下标从 0 开始，越界返回 0。",
  "空数组下 evm.blobhash(0) → 0");
for (const [name, line, label, field, sample] of [
  ["gasprice", 32, "本次交易的 gas 单价", "gasPrice", 8],
  ["coinbase", 37, "当前区块的费用接收地址", "header.coinbase", 90],
  ["timestamp", 38, "当前区块的时间戳，单位为秒", "header.timestamp", 1700000000],
  ["number", 39, "当前区块高度", "header.number", 100],
  ["prevrandao", 40, "当前区块提供的随机数混合值", "header.prevRandao", 123],
  ["gaslimit", 41, "当前区块的 gas 上限", "header.gasLimit", 30000000],
  ["chainid", 42, "当前链的标识符", "header.chainId", 1],
  ["basefee", 44, "当前区块每单位 gas 的基础费用", "header.baseFeePerGas", 10],
  ["blobbasefee", 46, "当前区块每单位 blob gas 的基础费用", "header.blobBaseFee", 2]
]) {
  native(`evm.${name}`, line, `evm.${name}() → uint256`, `读取${label}。`,
    `取执行环境中的 ${field}，用一个 256 位字返回。`,
    `给定 ${field} = ${sample}，evm.${name}() → ${sample}`);
}
native("evm.sload", 47, "evm.sload(key) → uint256", "从当前账户的持久存储读取一个槽。槽号是键，每个槽装一个 256 位字。",
  "读取当前地址的 storage[key]，未写入的空槽值为 0。成功访问后该键变热，Osaka 下冷读耗 2100 gas，热读耗 100 gas。",
  "当前账户的 7 号槽保存 11 时，evm.sload(7) → 11");
native("evm.sstore", 48, "evm.sstore(key, value) → unit", "把一个 256 位字写入当前账户的持久存储。",
  "静态执行禁止写入。在可写帧中，剩余 gas ≤ 2300 或不足以支付实际费用都会触发 OutOfGas。通过检查后更新 storage[key]，子帧回退时撤销写入。",
  "可写且 gas 充足时\nevm.sstore(7, 11);\nevm.sload(7) → 11");
native("evm.tload", 49, "evm.tload(key) → uint256", "读取当前账户的瞬态存储，数据只在本次交易内有效。",
  "返回当前地址的 tstorage[key]，它与持久存储 storage 独立。",
  "瞬态槽 7 保存 22 时，evm.tload(7) → 22");
native("evm.tstore", 50, "evm.tstore(key, value) → unit", "写入当前账户的瞬态存储。",
  "静态执行禁止写入。成功时更新 tstorage[key]，持久存储的同名键不受影响。",
  "可写且 gas 充足时\nevm.tstore(7, 22);\nevm.tload(7) → 22");
native("evm.gas", 160, "evm.gas() → uint256", "读出此刻当前帧剩余的 gas。读数本身也要付费。",
  "执行 GAS 前若剩余 g ≥ 2，先扣 2，再返回 (g − 2) mod 2^256。否则以 OutOfGas 异常结束。",
  "调用前有 100 gas → evm.gas() 返回 98");
native("evm.accountCode", 219, "evm.accountCode(target) → bytes", "读取指定账户的完整代码快照。",
  "用低 160 位取地址，将该地址标为已访问，并返回此刻的账户代码。该操作本身不收复制费。",
  '账户 90 的代码为 hex"600100" 时，evm.accountCode(90) → hex"600100"');
native("evm.calldata", 223, "evm.calldata() → bytes", "取得当前调用收到的完整输入字节。",
  "从当前帧的 executionEnv.calldata 取不可变快照，原样保留前导零和选择器，不做 ABI 解码。",
  '输入为 hex"00ab" 时，evm.calldata() → hex"00ab"');
native("evm.code", 224, "evm.code() → bytes", "把当前帧的代码作为字节串来读。",
  "返回执行环境的 code 快照。主表达式从 @code 取得这段数据，省略 @code 时为空串。",
  '@code(hex"600100") → evm.code() 为 hex"600100"');
native("evm.returndata", 225, "evm.returndata() → bytes", "取得最近一次交互的完整返回字节，也可能是回退数据。",
  "返回当前帧 returnData 的不可变快照，初始为空串。后续调用可替换 returnData，但不会改变此前保存的快照。",
  '子调用回退并带回 hex"abcd" → evm.returndata() 为 hex"abcd"');

// Calls with two live views and calls with a single immutable input share
// the same child-frame rules. Only the former write into the caller's buffer.
for (const [name, line, hasValue, summary] of [
  ["call", 59, true, "调用目标账户，可随调用转入 value 指定的 wei。"],
  ["callcode", 60, true, "借用目标代码，使用当前账户的地址和存储。子帧看到指定的 value，目标账户不收款。"],
  ["delegatecall", 61, false, "借用目标代码，沿用当前地址、存储、调用者和调用金额。"],
  ["staticcall", 62, false, "以只读模式调用目标，金额为 0。子帧不能写存储或发日志。"]
]) {
  const params = hasValue ? "gas, target, value" : "gas, target";
  const args = hasValue ? "5000, 4, 0" : "5000, 4";
  native(`evm.${name}_into`, line, `evm.${name}_into(${params}, input, output) → (bool, bytes)`,
    summary + "从 buffer 读取输入，把能放下的返回字节写回。",
    "input、output 都是 BufferView。先取输入，调用者恢复时将回复 r 的前 min(len(r), output.count) 字节覆盖到输出起点，其余位置不动。返回 (成功标志, r)，包括完整回退数据。",
    `buffer = hex"aabb"，地址 4 原样返回输入\nevm.${name}_into(${args}, buffer.view(0, 2), buffer.view(1, 1))\n→ (true, hex"aabb")，buffer 变为 hex"aaaa"`);
  native(`evm.${name}`, line, `evm.${name}(${params}, data) → (bool, bytes)`, summary,
    "data 是不可变输入字节串。调用者恢复后得到成功标志和完整返回数据，子调用回退时得到 (false, 回退数据)。不向调用者的 buffer 写回。",
    `地址 4 原样返回输入\nevm.${name}(${args}, hex"aabb") → (true, hex"aabb")`);
}
for (let count = 0; count <= 4; count++) {
  const params = Array.from({length: count}, (_, i) => `, topic${i}`).join("");
  const topics = Array.from({length: count}, (_, i) => 10 + i);
  const args = topics.map(t => `, ${t}`).join("");
  const result = `→ 主题 [${topics.join(", ")}]，数据 hex"aabb"`;
  native(`evm.emit${count}`, 52 + count, `evm.emit${count}(view${params}) → unit`,
    `从当前 buffer 取数据，发出带 ${count} 个主题的日志。`,
    "按视图的起点和长度取字节，越界补零。成功时把当前地址、按参数顺序排列的主题和数据追加到日志。静态执行禁止发日志。",
    `buffer = hex"aabb" 时\nevm.emit${count}(buffer.view(0, 2)${args})\n${result}`);
  native(`evm.log${count}`, 52 + count, `evm.log${count}(data${params}) → unit`,
    `用给定字节串发出带 ${count} 个主题的日志。`,
    "成功时把当前地址、按参数顺序排列的主题和 data 追加到日志。保留原 buffer。静态执行禁止发日志。",
    `evm.log${count}(hex"aabb"${args})\n${result}`);
}
for (const [name, line, init, derivation] of [
  ["create", 57, "initCode", "由创建者地址和 nonce 确定地址。"],
  ["create2", 58, "initCode, salt", "由创建者地址、salt 和初始化代码哈希确定地址。"]
]) {
  for (const fromView of [false, true]) {
    const token = `evm.${name}${fromView ? "_from" : ""}`;
    const data = fromView ? "buffer.view(0, 0)" : 'hex""';
    native(token, line, `${token}(value, ${init}) → (uint256, bytes)`,
      `创建合约，初始化代码来自${fromView ? "当前 buffer 的视图" : "给定的字节串"}。` + derivation,
      "子帧成功后将初始化输出安装为合约代码，调用者得到 (新地址, 空串)。子帧回退时得到 (0, 回退数据)。静态执行禁止创建。",
      `余额为 0、可写且 gas 充足时\n${token}(1, ${data}${name === "create2" ? ", 7" : ""}) → (0, hex"")`);
  }
}
native("evm.selfdestruct", 63, "evm.selfdestruct(beneficiary) → never",
  "处理当前账户的余额，将账户记入自毁集合并结束本帧。",
  "受益人与本账户不同时向其转移全部余额。成功时以空数据结束，静态执行禁止此操作。代码和存储是否最终删除由交易结算规则决定。",
  "账户 90 有 7 wei，账户 80 为空。成功执行 evm.selfdestruct(80) → 账户 80 收到 7 wei");
native("stop", 210, "stop → never", "成功结束当前调用帧，返回空数据。",
  "将 halt 设为 Success，hReturn 设为空字节串。当前帧后续表达式不再执行。",
  'stop → Success，返回 hex""');
native("return", 216, "return data → never", "成功结束当前调用帧，把给定字节串交给调用者。",
  "先求出 data，再把 halt 设为 Returned，hReturn 设为这段原始字节。没有附加的编码或补零。",
  'return hex"00ab" → 成功返回 hex"00ab"');
native("revert", 217, "revert data → never", "结束当前调用帧并报告回退，可以带回错误数据。",
  "先求出 data，再令 halt = Reverted，hReturn = data。若为子调用，恢复调用者时撤销子帧的状态变更，保留回退数据与未用 gas。",
  'revert hex"abcd" → 调用者收到 (false, hex"abcd")');
native("invalid", 211, "invalid → never", "以无效指令异常结束当前调用帧。",
  "令 halt = Exception InvalidInstruction。若出现在子调用中，恢复调用者时回滚子帧，返回失败与空数据，不退还子帧剩余 gas。",
  '子调用执行 invalid → 调用者收到 (false, hex"")');
native("evm.bad_jump", 212, "evm.bad_jump() → never", "所选路径上的无条件跳转目标无效。",
  "若剩余 gas ≥ 8，以 BadJumpDestination 结束，否则以 OutOfGas 结束。不会发生跳转。",
  "剩余 8 gas 时，evm.bad_jump() → BadJumpDestination");
native("evm.bad_branch", 213, "evm.bad_branch() → never", "已经选中的条件跳转目标无效。",
  "若剩余 gas ≥ 10，以 BadJumpDestination 结束，否则以 OutOfGas 结束。不会重新判断条件。",
  "剩余 9 gas 时，evm.bad_branch() → OutOfGas");
native("evm.stack_underflow", 214, "evm.stack_underflow(minimum) → never", "这条路径上原指令所需的栈元素不足。",
  "参数是 gas 门槛。若剩余 gas ≥ minimum，报告 StackUnderflow，否则报告 OutOfGas。",
  "剩余 3 gas 时，evm.stack_underflow(3) → StackUnderflow");

// Resource checkpoints are executed only on the selected path.
machine("@gas", 138, "@gas(fee, …) expr", "执行紧随其后的表达式之前，先按顺序支付这些费用。阅读视图隐藏了这些标注。",
  "每次执行到此处都从左到右逐项检查并扣费。某项支付失败就以 OutOfGas 停止，保留失败前的 gas 记录。全部通过后才求值 expr。",
  "还剩 4 gas 时，@gas(3, 2) stop\n→ 先扣 3，剩 1 不够付 2，触发 OutOfGas");
fee("memory", 39, "memory(base, start, n, rate)", "给访问一段内存计费。只为本次新增的内存范围支付扩展费。",
  "设原字数 w，n > 0 时新字数 v = max(w, ⌈(start + n)/32⌉)，n = 0 时 v = w。费用为 base + C(v) − C(w) + rate × ⌈n/32⌉，C(w) = 3w + ⌊w²/512⌋。",
  "从 0 字开始，memory(3, 64, 32, 0)\n→ 扩至 3 字，收 3 + 9 = 12 gas");
fee("ranges", 31, "ranges(base, a, b, n, rate)", "一起计算两段等长内存的扩展费，复制费只算一次。",
  "n > 0 时字数扩至原值与 ⌈(max(a,b) + n)/32⌉ 的较大者，n = 0 时不扩展。费用为 base + 内存扩展差额 + rate × ⌈n/32⌉。",
  "从 0 字开始，ranges(3, 0, 32, 32, 3)\n→ 扩至 2 字，收 3 + 6 + 3 = 12 gas");
fee("reply_range", 70, "reply_range(base, dst, src, n, rate)", "从返回数据复制前，先检查源范围并计算目标内存的费用。",
  "gas 不足 base 时先报 OutOfGas。否则若 src + n 超过返回数据长度，报 InvalidMemoryAccess，即使 n 为 0 也检查。通过后按 memory(base, dst, n, rate) 计费。",
  "有 2 字节回复且 gas 充足时\nreply_range(3, 0, 1, 2, 3) → InvalidMemoryAccess");
fee("account_range", 77, "account_range(base, owner, dst, n, rate)", "为复制外部账户代码计费，考虑目标内存和账户是否已经访问过。",
  "按 memory(base, dst, n, rate) 计费，并为低 160 位所指的冷账户加收 2500 gas，热账户不加收。",
  "从 0 字开始，账户 90 为冷账户\naccount_range(100, 90, 0, 32, 3) → 2606 gas");
fee("exponent", 27, "exponent(base, power)", "按指数占多少个有效字节计算幂运算的费用。",
  "要求 0 ≤ power < 2^256。费用为 base + 50 × k，其中 k 是指数去掉前导零后的字节数，指数为 0 时 k = 0。",
  "exponent(10, 256) → 10 + 50 × 2 = 110 gas");
fee("amount", 23, "amount(n)", "把给定数值直接当作要支付的 gas。",
  "n 可以是自然数常量、数值局部变量或长度局部变量。解析为自然数后扣除等量 gas，内存字数不变。",
  "x0 为 7 时，amount(x0) → 7 gas");
fee("branch", 24, "branch(test, yes, no)", "根据已算好的布尔变量选择一笔固定费用。",
  "test 为 true 时收 yes，否则收 no。读取局部值时不会重新执行原来的条件表达式。",
  "x0 为 false 时，branch(x0, 3, 2) → 2 gas");
native("resource.paid_words", 218, "resource.paid_words() → uint256",
  "读取已支付扩展费的内存规模，单位为 32 字节的字。",
  "返回当前帧的 activeWords。这个计费记录可以大于实际构造出来的 buffer 所占字数。",
  "初始内存为空时\n@gas(memory(3, 64, 32, 0)) resource.paid_words() → 3");

// Exact lengths, snapshots and named locations.
layout("length", 16, "length(n)", "用自然数表示精确长度。",
  "n ≥ 0，不限制在 256 位内。与普通数值字是不同的类型，转换成 uint256 时需要检查上界。",
  "length.add(length(2), length(3)) → length(5)");
value("len", 467, "len(xs) → length", "数一数字节串中有多少字节。",
  "返回自然数长度。每对十六进制字符算一个字节，前导零也计入。",
  'len(hex"000102") → length(3)');
value("length.of_uint", 468, "length.of_uint(x) → length", "把一个 256 位字转成精确长度。",
  "将 x 的位模式按无符号数解释，得到同值的自然数。",
  "length.of_uint(32) → length(32)");
value("length.to_uint", 471, "length.to_uint(n) → uint256", "检查长度能否放进一个 EVM 字。",
  "要求 n < 2^256，满足时返回这个值，否则求值卡住。", "length.to_uint(length(32)) → 32");
for (const [name, line, symbol, result] of [
  ["add", 425, "+", "length(5)"], ["sub", 426, "−", "length(1)"],
  ["mul", 428, "×", "length(6)"], ["le", 429, "≤", "false"],
  ["lt", 430, "<", "false"], ["eq", 431, "=", "false"]
]) {
  value(`length.${name}`, line, `length.${name}(a, b) → ${result === "false" ? "bool" : "length"}`,
    `对两个精确长度计算 a ${symbol} b。`,
    "按自然数运算，不发生 256 位回绕。" + (name === "sub" ? "要求 b ≤ a，否则求值卡住。" : ""),
    `length.${name}(length(3), length(2)) → ${result}`);
}
value("exact.zeros", 481, "exact.zeros(n) → bytes", "按精确长度生成全零字节串。",
  "n 的类型是 length，结果恰有 n 个字节，每个字节都等于 00。", 'exact.zeros(length(2)) → hex"0000"');
for (const [name, line, count, result] of [
  ["slice", 435, 1, "bb"], ["slice_zero_padded", 436, 2, "bb00"], ["slice_clamped", 438, 2, "bb"]
]) {
  const base = terms.get(name);
  value(`exact.${name}`, line, `exact.${base.signature}`, base.summary,
    "start 和 n 都是 length。" + base.rule,
    `exact.${name}(hex"aabb", length(1), length(${count})) → hex"${result}"`);
}
value("exact.with_bytes", 489, "exact.with_bytes(xs, start, data) → bytes",
  "用精确偏移覆盖已有字节，结果仍与原串等长。", "start 是 length。" + terms.get("with_bytes").rule,
  'exact.with_bytes(hex"abcd", length(0), hex"11") → hex"11cd"');
codec("view_literal", 914, "view_literal(start, count) → BufferView", "直接用常量指定共享缓冲区的一段范围。",
  "保存两个十进制 256 位数。使用时才按 [start, start + count) 访问当前 buffer。",
  "view_literal(1, 2) → 范围 [1, 3)");
codec("reply_literal", 921, "reply_literal(ok, data) → CallResult", "用给定的成功标志和字节串构造一个结果值。",
  "只产生 (bool, bytes) 的快照，不发起调用或更新当前帧的返回数据。",
  'reply.success(reply_literal(false, hex"aa")) → false');
value("reply.success", 428, "reply.success(r) → bool", "取出已保存调用的成功标志。",
  "对结果快照 (ok, data) 返回 ok，后续交互不改变它。",
  'reply.success(reply_literal(false, hex"aa")) → false');
value("reply.data", 431, "reply.data(r) → bytes", "取出已保存调用的完整回复。",
  "对结果快照 (ok, data) 返回 data，即使 ok 为 false 也保留原始字节。",
  'reply.data(reply_literal(false, hex"aa")) → hex"aa"');
value("reply.unpack", 434, "reply.unpack(r) → (bool, bytes)", "把一个已保存的调用结果拆成两个值。",
  "第一个值是成功标志，第二个值是完整回复。不会重新发起调用。",
  'reply.unpack(reply_literal(false, hex"aa")) → (false, hex"aa")');
value("slot.mapping", 59, "slot.mapping(root, key) → uint256", "计算一个映射键的存储槽号。只算位置，读值还要执行 evm.sload。",
  "先将 key、root 分别编码为大端 32 字节，按此顺序拼接后求 Keccak-256，摘要解释为无符号数。",
  "slot.mapping(0, 0) →\n0xad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5");
value("slot.mapping_bytes", 56, "slot.mapping_bytes(root, key) → uint256", "用原始字节串作为映射键，计算存储槽号。",
  "直接拼接 key 与 root 的 32 字节大端表示。对拼接结果取 Keccak-256，按无符号数解释，不读存储。",
  'slot.mapping_bytes(0, hex"") →\n0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563');
value("slot.offset", 419, "slot.offset(base, delta) → uint256", "从基准槽号偏移若干槽，可用于结构体成员定位。",
  "返回 (base + delta) mod 2^256。只算位置，不读取字段值。", "slot.offset(7, 2) → 9");
value("slot.array", 420, "slot.array(root, i) → uint256", "计算每项占一个槽的动态数组元素位置，下标从 0 开始。",
  "令 h 为 root 的 32 字节大端表示的 Keccak-256 数值。返回 (h + i) mod 2^256，不检查数组长度，也不读存储。",
  "slot.array(0, 1) →\n0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e564");
value("slot.strided", 63, "slot.strided(root, i, stride) → uint256", "按每项占用的槽数定位动态数组元素。",
  "令 h 为 root 的 32 字节大端表示的 Keccak-256 数值。返回 (h + i × stride) mod 2^256，不检查下标。",
  "slot.strided(0, 2, 3) →\n0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e569");

// Parameterized operations. The concrete type list belongs in the
// signature. Examples use small layouts that can be checked by hand.
layout("pack_bytes", 149, "pack_bytes() → bytes", "把各字段按顺序拼成一个字节串。",
  "没有布局和参数时，拼接零段字节得到空串。", 'pack_bytes() → hex""');
value("abi.encode", 154, "abi.encode() → bytes", "将空参数表按 ABI 编码。",
  "零个参数不产生头部或尾部，结果为空字节串。", 'abi.encode() → hex""');
value("abi.is_canonical", 396, "abi.is_canonical(xs) → bool", "检查字节串是否为无参数的 ABI 编码。",
  "没有给定字段类型时，只有空串能通过重新编码检查。", 'abi.is_canonical(hex"") → true');
const fields = entries("Layout", templates);
const typed = entries("Values", templates);
const names = entries("Machine", templates);
names("x", 117, "", "局部名字。编号只用来区分名字，不表示变量的值、类型或存储槽。",
  "读取时在当前作用域中从内到外查找最近的同名绑定。使用已算出的值，不会重新执行右侧表达式。",
  "let x0 = 7;\n(x0 + 2) → 9");
names("f", 106, "(…)", "文档中声明的函数。编号用来匹配函数声明。",
  "实参从左到右求值，然后按位置绑定形参。函数体结束后恢复调用者的局部环境，返回函数体的结果。",
  "fn f0(x0: uint256) -> uint256 { (x0 + 1) }\nf0(4) → 5");
fields("pack_bytes", 149, "(…) → bytes", "按尖括号内的顺序把字段紧密拼成字节串。",
  "数值只保留指定宽度的低位，按大端序写入。address 占 20 字节，bytesN 要求长度恰为 N，末尾 bytes 原样追加。",
  'pack_bytes<uint16, uint8>(258, 3) → hex"010203"');
fields("unpack_bytes", 154, "(xs) → 字段值", "按给定布局从左向右拆开字节串。",
  "固定字段必须读够，数值按大端序解释，有符号数做符号扩展。末尾 bytes 接收剩余数据，否则不允许有剩余字节。",
  'unpack_bytes<uint16, uint8>(hex"010203") → (258, 3)');
fields("pack_bits", 122, "(…) → uint256", "把多个字段按位拼成一个 256 位字，第一项占最高位。",
  "布局总宽度必须等于 256。每个整数只保留指定位数的低位，bool 占 1 位，true 为 1。",
  "pack_bits<uint248, uint8>(1, 2) → 258");
fields("unpack_bits", 127, "(x) → 字段值", "按照给定的位宽，从最高位到最低位依次拆出字段。",
  "总位宽必须等于 256。无符号字段零扩展，有符号字段按各自位宽解释补码，布尔字段读取一位。",
  "unpack_bits<uint248, uint8>(258) → (1, 2)");
typed("cast", 348, "(x) → uint256", "只取指定宽度的低位，再把它扩展到一个 256 位字。",
  "uintN 将高位补零，intN 将高位补成第 N − 1 位的值。要求 1 ≤ N ≤ 256。",
  "cast<uint8>(258) → 2\ncast<int8>(255) → −1 的 256 位补码");
typed("field", 217, "(x) → 字段值", "从给定的 256 位字中读取指定字段。at 后面的编号从 0 开始。",
  "先按完整布局从高到低拆分，再选择编号对应的分量。可选的字段名只作标记，不改变计算。",
  "field.at1<uint248, uint8>(258) → 2");
typed("with_field", 223, "(x, value) → uint256", "只替换一个位字段，其余位保持不变。",
  "把 x 按布局拆开，按从高到低、从 0 开始的编号替换对应分量，再重新打包。产生新字，存储写入需另外执行。",
  "with_field.at1<uint248, uint8>(258, 9) → 265");
typed("abi.packed_store", 373, "(buffer, pos0, word0, …) → bytes", "把一组字段按给出的起点依次写成一个新字节串。",
  "每一对位置和值写入完整的 32 字节大端字，后写覆盖先写。类型表示字段前缀的逻辑宽度。保留最后一个字的尾部，也保留所有实际地址重叠。",
  "abi.packed_store<address, address>(buffer, 32, a, 52, b) → 两个 20 字节前缀和 b 的 12 个尾字节");
typed("abi.packed_window", 380, "(buffer, start, count) → bytes", "从同一个字节快照读取紧密排列的字段，常用作哈希输入。",
  "长度匹配时按各字段的字节宽度依次读取并拼接。长度变化时按实际 count 读取。两种情况下都从 start 开始，缺失补零。",
  'abi.packed_window<bytes1, bytes2>(hex"ff1234", 0, 3) → hex"ff1234"');
typed("abi.encode", 154, "(…) → bytes", "按 ABI 规则编码一组参数，函数选择器需另行添加。",
  "每项头部占 32 字节。静态字段须符合声明类型，动态 bytes 的头部是相对参数区起点的偏移，尾部存长度和原文并向右补零至 32 字节的倍数。",
  `abi.encode<uint8>(128) →\n${word128}`);
typed("abi.decode", 196, "(xs) → 字段值", "按指定类型严格解码 ABI 参数。",
  "解出字段后重新编码，要求逐字节等于 xs。偏移、补零、字段范围或总长度不合要求时求值卡住。",
  `abi.decode<uint8>(${word128})\n→ 128`);
typed("abi.is_canonical", 396, "(xs) → bool", "判断字节串能否按给定类型严格解码。",
  "abi.decode 按同一布局成功时返回 true，否则返回 false。额外的尾随字节也会导致检查失败。",
  "abi.is_canonical<bool>(pack_bytes<uint256>(2)) → false");
typed("slot.packed", 68, "(root, i) → (uint256, uint256)", "计算紧密排列的数组元素所在槽号及它从低位开始的位偏移。",
  "设位宽为 w，k = ⌊256/w⌋。槽号为 slot.array(root, ⌊i/k⌋)，位偏移为 (i mod k) × w。元素不跨槽，操作不读存储。",
  "slot.packed<uint24>(0, 12) → 第 2 个数据槽，位偏移 48");

// Restrict parameterized help to the field forms accepted by Layout,
// Values and Declarations. A prefix alone must never identify an operation.
function layoutTerm(name, list) {
  const parts = list.split(", ");
  const sizes = parts.map(part => {
    if (part === "bool") return 1;
    const n = /^u?int([1-9]\d{0,2})$/.exec(part);
    return n && Number(n[1]) <= 256 ? Number(n[1]) : 0;
  });
  const numeric = i => sizes[i] > 0 && parts[i] !== "bool";
  const byteField = (part, i) => (numeric(i) && sizes[i] % 8 === 0) ||
    part === "address" || /^bytes[1-9]\d*$/.test(part);
  const wordField = (part, i) => byteField(part, i) &&
    (!part.startsWith("bytes") || Number(part.slice(5)) <= 32);

  if (name === "cast") return parts.length === 1 && numeric(0) ? name : null;
  if (/^slot\.packed(?:\.[a-zA-Z_]\w*)?$/.test(name)) {
    return parts.length === 1 && wordField(parts[0], 0) ? "slot.packed" : null;
  }
  if (name === "pack_bytes" || name === "unpack_bytes") {
    return parts.every((p, i) => byteField(p, i) || (p === "bytes" && i === parts.length - 1)) ? name : null;
  }
  if (name === "abi.packed_store" || name === "abi.packed_window") {
    return parts.length > 0 && parts.every(wordField) ? name : null;
  }
  if (name === "abi.encode" || name === "abi.decode" || name === "abi.is_canonical") {
    return parts.every((p, i) => p === "bool" || p === "bytes" || wordField(p, i)) ? name : null;
  }
  if (sizes.includes(0) || sizes.reduce((a, b) => a + b, 0) !== 256) return null;
  if (name === "pack_bits" || name === "unpack_bits") return name;
  const field = /^((?:with_)?field)(?:\.[a-zA-Z_]\w*)?\.at(0|[1-9]\d{0,2})$/.exec(name);
  return field && Number(field[2]) < parts.length ? field[1] : null;
}

const codecPattern = entries("Codec", templates);
codecPattern("localRange", 666, "xA..xB", "连续的局部变量，包含起点和终点。",
  "从起始编号到末尾依次展开。每个变量保持独立的位置和类型，最多 128 项。", "x3..x6 → x3, x4, x5, x6");
codecPattern("repeatedType", 708, "uint256*N", "连续 N 个结果的类型都是 uint256。",
  "函数或循环的结果类型中，星号右侧是重复次数。每项都是一个 256 位无符号整数。",
  "uint256*3 → uint256, uint256, uint256");

export function describeTerm(token) {
  if (typeof token !== "string") return null;
  if (terms.has(token)) return terms.get(token);
  const run = /^x(0|[1-9]\d{0,80})\.\.x(0|[1-9]\d{0,80})$/.exec(token);
  if (run) {
    const size = BigInt(run[2]) - BigInt(run[1]) + 1n;
    return size >= 3n && size <= 128n ? {...templates.get("localRange"), signature: token} : null;
  }
  const repeated = /^uint256\*([1-9]\d{0,2})$/.exec(token);
  if (repeated && Number(repeated[1]) >= 3 && Number(repeated[1]) <= 128) {
    const term = templates.get("repeatedType");
    return {...term, signature: token, summary: term.summary.replace("N", repeated[1])};
  }
  const slot = /^(slot\.(?:mapping|mapping_bytes|array|strided|offset))\.[a-zA-Z_]\w*$/.exec(token);
  if (slot) {
    const term = terms.get(slot[1]);
    return {...term, signature: term.signature.replace(slot[1], token)};
  }
  const layout = /^([\w.]+)<([\w, ]+)>$/.exec(token);
  const key = layout ? layoutTerm(layout[1], layout[2]) :
    /^[xf](?:0|[1-9]\d*)$/.test(token) ? token[0] : null;
  const term = templates.get(key);
  return term ? {...term, signature: token + term.signature} : null;
}
