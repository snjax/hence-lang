"use strict";

const select = (selector) => document.querySelector(selector);
const root = new URL(document.body.dataset.root, location.href);
document.body.classList.add("enhanced");

const amount = select("#amount");
if (amount) {
  const fmt = new Intl.NumberFormat("ru-RU", {useGrouping: true});
  function calculate() {
    const x = 100 + amount.valueAsNumber;
    select("#amount-value").value = amount.value + " X";
    select("#reserve").textContent = x;
    for (const row of document.querySelectorAll("[data-round]")) {
      const y = row.dataset.round === "down" ? Math.floor(10000 / x) : Math.ceil(10000 / x);
      const product = x * y;
      const valid = product >= 10000 && product < 10000 + x;
      row.classList.toggle("loss", !valid);
      row.querySelector("b").textContent = x + " × " + y + " = " + fmt.format(product);
      row.querySelector("small").textContent = "Выплата " + (100 - y) + " Y";
      row.querySelector("strong").textContent = valid ? "Допустимо" : "Нарушение";
    }
  }
  amount.addEventListener("input", calculate);
  calculate();
  select(".slider").hidden = false;
}

const menu = select("#menu");
const sidebar = select("#sidebar");
function showMenu(open) {
  if (!menu) return;
  menu.setAttribute("aria-expanded", String(open));
  sidebar.classList.toggle("open", open);
  if (open) sidebar.querySelector("[aria-current]")?.focus();
}
if (menu) {
  const current = sidebar.querySelector("[aria-current]");
  if (current) sidebar.scrollTop = Math.max(0, current.offsetTop - sidebar.clientHeight / 2);
  menu.addEventListener("click", () => showMenu(!sidebar.classList.contains("open")));
  sidebar.addEventListener("click", event => {
    if (event.target.closest("a")) showMenu(false);
  });
  matchMedia("(max-width:900px)").addEventListener("change", () => showMenu(false));
  const links = Array.from(document.querySelectorAll("aside a"), a => [a, document.getElementById(decodeURIComponent(a.hash.slice(1)))]);
  let active;
  function updateAside() {
    let next;
    for (const [a, heading] of links) {
      if (heading && heading.getBoundingClientRect().top <= 120) next = a;
    }
    if (next === active) return;
    active?.removeAttribute("aria-current");
    active = next;
    if (active) {
      active.setAttribute("aria-current", "location");
      const parent = active.parentElement;
      if (active.offsetTop < parent.scrollTop || active.offsetTop + active.offsetHeight > parent.scrollTop + parent.clientHeight)
        parent.scrollTop = active.offsetTop - 50;
    }
  }
  addEventListener("scroll", updateAside, {passive:true});
  updateAside();
  if (navigator.clipboard) {
    for (const block of document.querySelectorAll("article pre")) {
      const wrap = document.createElement("div");
      wrap.className = "copy-wrap";
      const button = document.createElement("button");
      button.textContent = "Копировать";
      button.className = "copy";
      button.addEventListener("click", async () => {
        try {
          await navigator.clipboard.writeText(block.textContent);
          button.textContent = "Скопировано";
        } catch {
          button.textContent = "Буфер недоступен";
        }
        setTimeout(() => button.textContent = "Копировать", 1500);
      });
      block.replaceWith(wrap);
      wrap.append(block, button);
    }
  }
}

const finder = select("#find");
const dialog = select("dialog");
const input = select(".query input");
const results = select("#hence-results");
const normalize = s => s.toLocaleLowerCase("ru").replaceAll("ё", "е");
let index, loading, cursor;
const element = (tag, content) => {
  const node = document.createElement(tag);
  node.textContent = content;
  return node;
};
const message = text => results.replaceChildren(element("p", text));
function highlight(pos) {
  const n = results.childElementCount;
  if (!results.querySelector("a")) return;
  results.children[cursor]?.classList.remove("selected");
  cursor = (pos + n) % n;
  const link = results.children[cursor];
  link.classList.add("selected");
  dialog.scrollTop = Math.max(0, link.offsetTop - dialog.clientHeight / 2);
}
function search() {
  if (!index) return;
  const q = normalize(input.value.trim());
  if (!q) return message("Попробуйте «округление», «повторный вход» или «hence build».");
  const words = q.split(/\s+/);
  const hits = [];
  for (const entry of index) {
    const [title, heading, text] = entry.fields;
    let score = 0;
    for (const word of words) {
      const points = (heading.includes(word) ? 9 : 0) + (title.includes(word) ? 4 : 0) + (text.includes(word) ? 1 : 0);
      if (!points) { score = 0; break; }
      score += points;
    }
    if (!score) continue;
    if (heading === q) score += 40;
    if (heading.includes(q)) score += 15;
    if (text.includes(q)) score += 10;
    hits.push({entry, score});
  }
  results.replaceChildren();
  if (!hits.length) return message("Совпадений нет. Попробуйте часть слова.");
  for (const {entry} of hits.sort((a, b) => b.score - a.score).slice(0, 20)) {
    const [path, title, heading, body] = entry.raw;
    const text = entry.fields[2];
    const match = text.includes(q) ? q : words.find(w => text.includes(w));
    const start = match ? Math.max(0, text.indexOf(match) - 48) : 0;
    const link = document.createElement("a");
    link.href = new URL(path, root);
    if (title !== heading) link.append(element("small", title));
    link.append(element("b", heading), element("small", (start ? "…" : "") +
      body.slice(start, start + 155) + (body.length > start + 155 ? "…" : "")));
    results.append(link);
  }
  highlight(0);
}
async function openSearch() {
  showMenu(false);
  dialog.showModal();
  input.select();
  if (index) return search();
  if (loading) return;
  loading = true;
  message("Загружаем локальный индекс…");
  try {
    const res = await fetch(new URL("search.json", root));
    if (!res.ok) throw Error("Search unavailable");
    index = (await res.json()).map(raw => ({raw, fields: raw.slice(1).map(normalize)}));
    search();
  } catch {
    message("Индекс недоступен. Откройте сайт через HTTP и повторите поиск.");
  } finally {
    loading = false;
  }
}
finder.hidden = false;
if (/Mac|iPhone|iPad/.test(navigator.platform)) finder.querySelector("kbd").textContent = "⌘ K";
finder.addEventListener("click", openSearch);
input.addEventListener("input", search);
dialog.addEventListener("click", event => {
  if (event.target.closest("button,a") || event.target === dialog) dialog.close();
});
document.addEventListener("keydown", event => {
  if ((event.ctrlKey || event.metaKey) && event.key.toLowerCase() === "k" ||
      event.key === "/" && !dialog.open && !event.target.matches("input,textarea")) {
    event.preventDefault();
    if (dialog.open) input.select();
    else openSearch();
  } else if (dialog.open && event.key === "Escape") {
    event.preventDefault();
    dialog.close();
  } else if (event.target === input) {
    if (event.key === "Enter") results.querySelector(".selected")?.click();
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      event.preventDefault();
      highlight(cursor + (event.key === "ArrowDown" ? 1 : -1));
    }
  } else if (!dialog.open && event.key === "Escape" && sidebar?.classList.contains("open")) {
    showMenu(false);
    menu.focus();
  }
});
