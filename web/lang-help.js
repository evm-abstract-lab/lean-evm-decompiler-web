import {describeTerm, languageVersion} from "./lang-semantics.js";

// The canonical codec keeps operators, layout arguments and qualified names
// intact within a text node. The codec prints ascii"..." and hex"..." without
// escapes. Consume each quoted payload as one opaque match, including spaces,
// identifiers, operators and punctuation that would otherwise be terms.
// These offsets belong only to DOM text. They never enter the source map.
const lexeme = /"[^"\n]*"|0x[\da-f]+|\d+|evm-lang|x\d+\.\.x\d+|uint256\*[1-9]\d*|@?[a-zA-Z_]\w*(?:\.\w+)*(?:<\w+(?:, \w+)*>)?|\.\.<|==|!=|<<|>>|<=|>=|\+\+|\|\||&&|->|[!+*/%&|^<>=-]/g;
const $ = id => document.getElementById(id);

function caretAt(x, y) {
  const caret = document.caretPositionFromPoint?.(x, y);
  if (caret) return {node: caret.offsetNode, offset: caret.offset};
  const range = document.caretRangeFromPoint?.(x, y);
  if (range) return {node: range.startContainer, offset: range.startOffset};
}

// Account for both axes without scrolling the document or resetting a
// deliberate horizontal pan when the requested text is already visible.
export function revealText(code, rect, center = false) {
  if (!rect) return;
  const pane = code.getBoundingClientRect();
  if (center || rect.top < pane.top || rect.bottom > pane.top + code.clientHeight)
    code.scrollTop += rect.top - pane.top - code.clientHeight / 3;
  const left = rect.left - pane.left, right = rect.right - pane.left;
  if (rect.width > code.clientWidth - 16 && !center && right > 0 && left < code.clientWidth) return;
  if (left < 0 || right > code.clientWidth)
    code.scrollLeft += Math.min(left - 8, Math.max(0, right - code.clientWidth + 8));
}

function termAt(node, match) {
  if (match[0].startsWith('"')) return null;
  const entry = describeTerm(match[0]);
  if (!entry) return null;
  const range = new Range();
  range.setStart(node, match.index);
  range.setEnd(node, match.index + match[0].length);
  return {range, entry};
}

export function createTermHelp(code) {
  const button = $("term-help"), card = $("term-card");
  const prev = $("term-prev"), next = $("term-next");
  let active = null, returnFocus = null, timer;
  button.title = $("term-tip").textContent;

  function atPoint(x, y) {
    if (button.hidden) return;
    const caret = caretAt(x, y);
    if (!caret || !code.contains(caret.node) || caret.node.nodeType !== Node.TEXT_NODE) return;
    for (const match of caret.node.data.matchAll(lexeme)) {
      if (match.index > caret.offset) break;
      if (match.index + match[0].length < caret.offset) continue;
      const hit = termAt(caret.node, match);
      if (!hit) continue;
      // The nearest caret may belong to a neighbouring word or a blank
      // margin. Test each fragment separately for wrapped layout names.
      const rects = hit.range.getClientRects();
      for (let fragment = 0; fragment < rects.length; fragment++) {
        const rect = rects[fragment];
        if (x >= rect.left && x < rect.right && y >= rect.top && y < rect.bottom)
          return {...hit, fragment};
      }
    }
  }

  // Walk only to the next known term, including unmapped syntax and nested
  // expressions. Never build a second tree or a document-wide token index.
  function adjacent(node, offset, backwards = false) {
    const walker = document.createTreeWalker(code, NodeFilter.SHOW_TEXT);
    walker.currentNode = node;
    do {
      let last = null;
      if (node.nodeType === Node.TEXT_NODE) {
        for (const match of node.data.matchAll(lexeme)) {
          if (backwards && match.index >= offset) break;
          if (!backwards && match.index < offset) continue;
          const hit = termAt(node, match);
          if (!hit) continue;
          if (!backwards) return hit;
          last = hit;
        }
      }
      if (last) return last;
      node = backwards ? walker.previousNode() : walker.nextNode();
      offset = backwards ? Infinity : 0;
    } while (node);
  }

  function close() {
    clearTimeout(timer);
    if (!active) return;
    card.hidden = true;
    CSS.highlights?.delete("lang-term");
    active = returnFocus = null;
  }

  function dismiss() {
    const focus = returnFocus;
    close();
    focus?.focus({preventScroll: true});
  }

  function show(hit) {
    clearTimeout(timer);
    const {entry, range} = hit;
    // A tap may also have scrolled the original occurrence into view.
    const rect = range.getClientRects()[hit.fragment ?? 0];
    if (!rect) return;
    active = hit;
    $("term-signature").textContent = entry.signature;
    $("term-summary").textContent = entry.summary;
    $("term-rule").textContent = entry.rule;
    $("term-example").textContent = entry.example;
    const source = $("term-source");
    source.textContent = "Lean 定义 · " + entry.path.split("/").at(-1) + ":" + entry.line + " ↗";
    source.href = "https://github.com/evm-abstract-lab/lean-evm-lang/blob/" +
      languageVersion + "/" + entry.path + "#L" + entry.line;
    if (CSS.highlights) CSS.highlights.set("lang-term", new Highlight(range));
    prev.disabled = !adjacent(range.startContainer, range.startOffset, true);
    next.disabled = !adjacent(range.endContainer, range.endOffset);
    const above = rect.top - 20, below = innerHeight - rect.bottom - 20;
    card.style.maxHeight = Math.min(innerHeight - 24, Math.max(above, below)) + "px";
    card.hidden = false;
    card.scrollTop = 0;
    const left = Math.min(rect.left, document.documentElement.clientWidth - card.offsetWidth - 12);
    card.style.left = Math.max(12, left) + "px";
    const top = below >= card.offsetHeight || below >= above ?
      rect.bottom + 8 : rect.top - card.offsetHeight - 8;
    card.style.top = Math.max(12, Math.min(top, innerHeight - card.offsetHeight - 12)) + "px";
    active.scroll = code.scrollTop;
    active.left = code.scrollLeft;
    active.page = scrollY;
  }

  function browse(hit) {
    if (!hit) return;
    if (!returnFocus) returnFocus = card.contains(document.activeElement) ? code : document.activeElement;
    const rect = hit.range.getClientRects()[0];
    revealText(code, rect);
    const moved = hit.range.getClientRects()[0];
    if (moved.top < 0 || moved.bottom > innerHeight) code.scrollIntoView({block: "nearest"});
    show(hit);
    card.focus({preventScroll: true});
  }

  function start() {
    if (button.hidden) return;
    if (active) return browse(active);
    const focus = document.activeElement;
    if (focus !== code && code.contains(focus)) {
      const first = adjacent(focus, 0);
      if (first && focus.contains(first.range.startContainer)) return browse(first);
      // A resource occurrence can consist only of digits inside @gas(...).
      if (focus.classList.contains("role-resource")) return browse(adjacent(focus, 0, true));
      return;
    }
    const pane = code.getBoundingClientRect();
    const caret = caretAt(pane.left + 16, Math.max(pane.top, 0) + 18);
    browse(caret && code.contains(caret.node) ? adjacent(caret.node, caret.offset) : adjacent(code, 0));
  }

  button.onclick = start;
  $("term-close").onclick = dismiss;
  prev.onclick = () => browse(adjacent(active.range.startContainer, active.range.startOffset, true));
  next.onclick = () => browse(adjacent(active.range.endContainer, active.range.endOffset));
  document.addEventListener("keydown", e => {
    if (e.key === "Escape" && active) {
      e.preventDefault(); // In fullscreen a second Escape closes the dialog.
      dismiss();
    } else if (e.key === "F2" && (active || code.contains(e.target) || button === e.target)) {
      e.preventDefault();
      start();
    } else if (card.contains(e.target) && ["ArrowLeft", "ArrowRight"].includes(e.key)) {
      e.preventDefault();
      (e.key === "ArrowLeft" ? prev : next).click();
    }
  });
  document.addEventListener("focusin", e => {
    if (returnFocus && !card.contains(e.target)) close();
  });
  document.addEventListener("pointerdown", e => {
    if (!card.contains(e.target)) close();
  });
  code.addEventListener("pointermove", e => {
    if (e.pointerType === "touch" || e.buttons || returnFocus || button.hidden) return;
    clearTimeout(timer);
    const scroll = code.scrollTop, left = code.scrollLeft, page = scrollY;
    timer = setTimeout(() => {
      if (code.scrollTop !== scroll || code.scrollLeft !== left || scrollY !== page) return;
      const hit = atPoint(e.clientX, e.clientY);
      if (!hit) return close();
      if (!active || hit.range.startContainer !== active.range.startContainer ||
          hit.range.startOffset !== active.range.startOffset || hit.fragment !== active.fragment) show(hit);
    }, 160);
  });
  function leave(e) {
    if (e.pointerType === "touch") return;
    clearTimeout(timer);
    if (!returnFocus && active) timer = setTimeout(close, 230);
  }
  code.addEventListener("pointerleave", leave);
  card.addEventListener("pointerleave", leave);
  card.addEventListener("pointerenter", () => clearTimeout(timer));
  function onScroll() {
    if (active && (code.scrollTop !== active.scroll || code.scrollLeft !== active.left || scrollY !== active.page)) close();
  }
  code.addEventListener("scroll", onScroll);
  window.addEventListener("scroll", onScroll);
  window.addEventListener("resize", close);
  return {atPoint, show, close, setVersion(version) {
    close();
    button.hidden = version !== languageVersion;
    if (button.hidden) code.removeAttribute("aria-describedby");
    else code.setAttribute("aria-describedby", "term-tip");
  }};
}
