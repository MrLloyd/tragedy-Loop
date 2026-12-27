// 用主持人的令牌经 /seat 编辑草稿，检查轮询期间编辑及真实提交。
const assert = require('node:assert/strict')
const { spawn } = require('node:child_process')
const { resolve } = require('node:path')
const { createInterface } = require('node:readline')
const { chromium } = require('../.tools/preview/node_modules/playwright-core')

async function check(browser, [author, hero]) {
  const errors = []
  const open = async link => {
    const p = await browser.newPage()
    p.setDefaultTimeout(10000)
    p.on('pageerror', e => errors.push(e))
    await p.goto(link)
    await p.waitForSelector('#mask', {state:'hidden'})
    return p
  }
  const [page, other] = await Promise.all([author,hero].map(open))
  assert.equal(await other.locator('#edit').count(), 0)
  assert((await other.evaluate(() => ask({op:'draft',action:'form',data:{}}))).error)
  const original = await page.evaluate(() => ask({op:'view'}))
  const ready = () => page.waitForSelector('#form:not([inert]) #module')
  const click = async selector => { await page.click(selector); await ready() }
  const choose = async (selector,value) => { await page.selectOption(selector,value); await ready() }
  const change = async (selector,value) => {
    await page.fill(selector,value)
    await page.locator(selector).blur()
    await ready()
  }
  await click('header .primary')
  await page.fill('#title','四席测试 “A” <&>')
  await choose('#newEvent','FS.E1')
  await click('[onclick="addEvent()"]')
  const people = page.locator('[aria-label="当事人或版图"]')
  assert.equal(await people.count(),2)
  assert.equal(await people.last().inputValue(),'')
  assert.deepEqual(await people.last().locator('option').allTextContents(),
      ['请选择当事人或版图','医生','职员','男学生','女学生','医院','神社','都市','学校'])
  await people.last().selectOption('神社')
  await change('[onchange^="eventDay(2,"]','3')
  await choose('[onchange^="eventName(3,"]','FS.E2')
  assert.deepEqual(await page.evaluate(() => draft.sec.events['3']),['FS.E2','神社',''])
  assert.equal(await page.evaluate(() => draft.pub.calendar['3'][0]),'医院事故')
  await change('[onchange^="eventDay(3,"]','1')
  assert.match(await page.locator('#err').innerText(), /已有记录/)
  assert.equal(await people.last().inputValue(),'神社')
  await click('[onclick="removeEvent(3)"]')
  await choose('#newPerson','模仿犯')
  await click('[onclick="addPerson()"]')
  assert.equal(await page.getByText('附参指定复制对象').count(),1)
  await change('#extras','{"copy":"医生","b":0}')
  await page.waitForTimeout(1250)
  assert.equal(await page.inputValue('#title'),'四席测试 “A” <&>')
  assert.deepEqual(await page.evaluate(() => draft.sec.extras), {copy:'医生',b:0})
  assert.deepEqual(await page.evaluate(() => ask({op:'view'})),original)
  await choose('#module','MZ')
  assert.equal(await page.locator('[aria-label="公开名称"]').inputValue(),'自杀')
  assert.equal(await page.locator('[onchange^="eventName("]').inputValue(),'MZ.E3')
  await choose('#module','FS')
  await choose('[onchange^="changeRule(-1,"]','FS.R2')
  await click('[onclick="distribute()"]')
  await page.fill('#title','剧作家新剧本')
  await page.click('#launch')
  await page.waitForSelector('#edit',{state:'hidden'})
  assert.equal(await page.evaluate(() => data.sec.title),'剧作家新剧本')
  assert.equal(await page.evaluate(() => data.sec.y),'FS.R2')
  assert(!JSON.stringify(await other.evaluate(() => ask({op:'view'}))).includes('剧作家新剧本'))
  assert.deepEqual(errors,[])
  console.log('分席编辑器、事件日期与当事人、复制、公开名、附参、轮询隔离和新局提交通过')
}

async function main(){
  const server = spawn('python',['-B','-X','utf8','-m','preview.room'], {
    cwd:resolve(__dirname,'..'),windowsHide:true,stdio:['ignore','pipe','inherit']
  })
  let timer
  try {
    const links = await new Promise((accept,reject) => {
      const urls=[]
      timer=setTimeout(() => reject(Error('分席启动超时')),20000)
      createInterface({input:server.stdout}).on('line',line => {
        const link=line.match(/http:\/\/127\.0\.0\.1:\d+\/#[\w-]+$/)
        if(link)urls.push(link[0])
        if(urls.length===4)accept(urls)
      })
      server.once('error',reject)
      server.once('exit',code => reject(Error('分席程序已退出 '+code)))
    })
    const browser=await chromium.launch({channel:'msedge',headless:true})
    try { await check(browser,links) } finally { await browser.close() }
  } finally {
    clearTimeout(timer)
    server.kill()
  }
}

main().catch(e => {console.error(e);process.exitCode=1})
